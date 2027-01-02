import PulseCore.Refinement
import PulseCore.LandlordProofs

open Aeneas Aeneas.Std Result pulse_core PulseCore PulseCore.Refinement PulseCore.LandlordProofs

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace PulseCore.Proofs

/-! ## Private Characterization Lemmas -/

private theorem parentPow_one_eq_some (n : Nat) (sup : Array Std.U8 64#usize) (i : Nat)
    (hnot : ¬ (parentAt sup i = 255 ∨ parentAt sup i ≥ n)) :
    parentPow n sup 1 i = some (parentAt sup i) := by
  unfold parentPow
  have h0 : parentPow n sup 0 i = some i := rfl
  rw [h0]
  dsimp only
  rw [ite_eq_right hnot]

private theorem effectiveObserveRaw_bit_iff (g : types.PolicyGraph) (c : Std.U8)
    (hact : ActiveSeat g c.val) (t : Nat) :
    bitAt (effectiveObserveRaw g c) t = true ↔ ActiveAuth g c.val t := by
  unfold effectiveObserveRaw ActiveAuth
  have hsc64 : g.seat_count.val ≤ 64 := hact.2.1
  have hclt : c.val < g.seat_count.val := hact.2.2.1
  have hc64 : c.val < 64 := by omega
  have hactBit : ∀ k, bitAt (validSeatMask g.seat_count.val &&& ~~~g.revoked_mask) k =
      (decide (k < 64 ∧ k < g.seat_count.val) && (decide (k < 64) && !bitAt g.revoked_mask k)) := by
    intro k
    simp [bitAt_and, bitAt_validSeatMask, bitAt_not]
  cases hgu : bitAt g.is_guest c.val
  · simp only [Bool.false_eq_true, ↓reduceIte, bitAt_or, bitAt_and, bitAt_validSeatMask,
      bitAt_not, bitAt_bitOfMask, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    constructor
    · rintro (⟨hobs, ⟨ht64, htsc⟩, _, hrev⟩ | ⟨_, rfl⟩)
      · exact ⟨htsc, hrev, Or.inr hobs⟩
      · exact ⟨hact.2.2.1, hact.2.2.2, Or.inl rfl⟩
    · rintro ⟨htsc, hrev, rfl | hobs⟩
      · exact Or.inr ⟨hc64, rfl⟩
      · exact Or.inl ⟨hobs, ⟨by omega, htsc⟩, by omega, hrev⟩
  · simp only [↓reduceIte]
    set gw := arrGet g.gateway_target c.val
    by_cases hgw : gw.val < g.seat_count.val ∧ gw ≠ c ∧ bitAt g.is_gateway gw.val = true ∧
        bitAt (validSeatMask g.seat_count.val &&& ~~~g.revoked_mask) gw.val = true ∧
        bitAt (arrGet g.observe_grants c.val) gw.val = true
    · rw [ite_eq_left hgw]
      simp only [bitAt_or, bitAt_bitOfMask, Bool.or_eq_true, decide_eq_true_eq]
      have hgwRev : bitAt g.revoked_mask gw.val = false := by
        have h := hgw.2.2.2.1
        rw [hactBit] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        exact h.2.2
      have hgwNe : gw.val ≠ c.val := fun heq => hgw.2.1 (UScalar.eq_of_val_eq heq)
      constructor
      · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
        · exact ⟨hact.2.2.1, hact.2.2.2, Or.inl rfl⟩
        · exact ⟨hgw.1, hgwRev, Or.inr ⟨rfl, hgwNe, hgw.2.2.1, hgw.2.2.2.2⟩⟩
      · rintro ⟨htsc, hrev, rfl | ⟨rfl, _, _, _⟩⟩
        · exact Or.inl ⟨hc64, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
    · rw [ite_eq_right hgw]
      simp only [bitAt_bitOfMask, decide_eq_true_eq]
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨hact.2.2.1, hact.2.2.2, Or.inl rfl⟩
      · rintro ⟨htsc, hrev, rfl | ⟨rfl, hne, hisgw, hobs⟩⟩
        · exact ⟨hc64, rfl⟩
        · exfalso
          apply hgw
          refine ⟨htsc, fun heq => hne (UScalar.val_eq_of_eq heq), hisgw, ?_, hobs⟩
          rw [hactBit]
          simp [show gw.val < 64 by omega, htsc, hrev]

private theorem checkSupBoundsSpec_preserved (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i (ec : Std.U8), i + rem = n → ec ≠ 0#u8 →
      checkSupBoundsSpec n sup ec i = ec := by
  intro rem
  induction rem with
  | zero =>
    intro i ec hi _
    have hge : ¬ i < n := by omega
    unfold checkSupBoundsSpec
    simp [hge]
  | succ r ih =>
    intro i ec hi hne
    have hlt : i < n := by omega
    unfold checkSupBoundsSpec
    simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (i + 1) ec (by omega) hne

private theorem checkSupBoundsSpec_zero_iff (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i, i + rem = n →
      (checkSupBoundsSpec n sup 0#u8 i = 0#u8 ↔
        ∀ k, i ≤ k → k < n → (parentAt sup k = 255 ∨ parentAt sup k < n) ∧ parentAt sup k ≠ k) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < n := by omega
    unfold checkSupBoundsSpec
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < n := by omega
    unfold checkSupBoundsSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases hinv : (arrGet sup i).val ≠ 255 ∧ (arrGet sup i).val ≥ n
    · rw [ite_eq_left hinv]
      rw [checkSupBoundsSpec_preserved n sup r (i + 1) 1#u8 (by omega) (by decide)]
      constructor
      · intro h; cases h
      · intro hall
        have hiok := (hall i (Nat.le_refl i) hlt).1
        unfold parentAt at hiok
        omega
    · rw [ite_eq_right hinv]
      by_cases hself : (arrGet sup i).val = i
      · rw [ite_eq_left hself]
        rw [checkSupBoundsSpec_preserved n sup r (i + 1) 2#u8 (by omega) (by decide)]
        constructor
        · intro h; cases h
        · intro hall
          have hiok := (hall i (Nat.le_refl i) hlt).2
          unfold parentAt at hiok
          exact absurd hself hiok
      · rw [ite_eq_right hself]
        rw [ih (i + 1) (by omega)]
        constructor
        · intro hrest k hik hkn
          by_cases hkeq : k = i
          · subst hkeq
            unfold parentAt
            exact ⟨by omega, hself⟩
          · exact hrest k (by omega) hkn
        · intro hall k hik hkn
          exact hall k (by omega) hkn

private theorem checkSupBoundsSpec_first_err (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i (target : Nat), i + rem = n → i ≤ target → target < n →
      (∀ k, i ≤ k → k < target → (parentAt sup k = 255 ∨ parentAt sup k < n) ∧ parentAt sup k ≠ k) →
      (parentAt sup target ≠ 255 ∧ parentAt sup target ≥ n →
        checkSupBoundsSpec n sup 0#u8 i = 1#u8) ∧
      ((parentAt sup target = 255 ∨ parentAt sup target < n) ∧ parentAt sup target = target →
        checkSupBoundsSpec n sup 0#u8 i = 2#u8) := by
  intro rem
  induction rem with
  | zero =>
    intro i target hi _ _ _
    omega
  | succ r ih =>
    intro i target hi hit htn hprev
    have hlt : i < n := by omega
    unfold checkSupBoundsSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases hEq : i = target
    · subst hEq
      constructor
      · intro hbad
        unfold parentAt at hbad
        rw [ite_eq_left hbad]
        exact checkSupBoundsSpec_preserved n sup r (i + 1) 1#u8 (by omega) (by decide)
      · rintro ⟨hok, hself⟩
        unfold parentAt at hok hself
        have hnotbad : ¬ ((arrGet sup i).val ≠ 255 ∧ (arrGet sup i).val ≥ n) := by omega
        rw [ite_eq_right hnotbad, ite_eq_left hself]
        exact checkSupBoundsSpec_preserved n sup r (i + 1) 2#u8 (by omega) (by decide)
    · have hiok := hprev i (Nat.le_refl i) (by omega)
      unfold parentAt at hiok
      have h1 : ¬ ((arrGet sup i).val ≠ 255 ∧ (arrGet sup i).val ≥ n) := by omega
      have h2 : ¬ ((arrGet sup i).val = i) := hiok.2
      rw [ite_eq_right h1, ite_eq_right h2]
      exact ih (i + 1) target (by omega) (by omega) htn (fun k hik hkt => hprev k (by omega) hkt)

private theorem checkSupBoundsSpec_values (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i (ec : Std.U8), i + rem = n →
      (ec = 0#u8 ∨ ec = 1#u8 ∨ ec = 2#u8) →
      let r := checkSupBoundsSpec n sup ec i
      r = 0#u8 ∨ r = 1#u8 ∨ r = 2#u8 := by
  intro rem
  induction rem with
  | zero =>
    intro i ec hi hec
    have hge : ¬ i < n := by omega
    unfold checkSupBoundsSpec
    simp only [hge, ↓reduceDIte]
    exact hec
  | succ r ih =>
    intro i ec hi hec
    have hlt : i < n := by omega
    unfold checkSupBoundsSpec
    simp only [hlt, ↓reduceDIte]
    apply ih (i + 1) _ (by omega)
    split_ifs <;> simp [hec]

private theorem walkToRootSpec_preserved (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem steps (cur status depth : Std.U8), steps + rem = n → status ≠ 0#u8 →
      walkToRootSpec n sup cur status depth steps = (status, depth) := by
  intro rem
  induction rem with
  | zero =>
    intro steps cur status depth hi _
    have hge : ¬ steps < n := by omega
    unfold walkToRootSpec
    simp [hge]
  | succ r ih =>
    intro steps cur status depth hi hne
    have hlt : steps < n := by omega
    unfold walkToRootSpec
    simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (steps + 1) cur status depth (by omega) hne

private theorem walkToRootSpec_wf_equiv (n : Nat) (sup : Array Std.U8 64#usize)
    (hwf : WellFormedSupervision n sup) (hnoself : ∀ i, i < n → parentAt sup i ≠ i) :
    ∀ rem steps (cur depth : Std.U8), steps + rem = n → cur.val < n →
      ((walkToRootSpec n sup cur 0#u8 depth steps).1 = 1#u8 ↔ parentPow n sup rem cur.val = none) ∧
      ((walkToRootSpec n sup cur 0#u8 depth steps).1 = 1#u8 ∨
       (walkToRootSpec n sup cur 0#u8 depth steps).1 = 0#u8) := by
  intro rem
  induction rem with
  | zero =>
    intro steps cur depth hi _
    have hge : ¬ steps < n := by omega
    unfold walkToRootSpec
    simp [hge, parentPow]
  | succ r ih =>
    intro steps cur depth hi hcur
    have hlt : steps < n := by omega
    unfold walkToRootSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    set p := arrGet sup cur.val
    by_cases hpNo : p = types.NO_SEAT
    · simp only [hpNo, ↓reduceIte]
      rw [walkToRootSpec_preserved n sup r (steps + 1) cur 1#u8 (pack (steps + 1)) (by omega) (by decide)]
      have hp255 : parentAt sup cur.val = 255 := by
        unfold parentAt; change p.val = 255; rw [hpNo, no_seat_val]
      have h1 : parentPow n sup 1 cur.val = none := by
        simp [parentPow, hp255]
      have hnone : parentPow n sup (r + 1) cur.val = none := by
        have := parentPow_none_add n sup cur.val 1 r h1
        rwa [Nat.add_comm] at this
      simp [hnone]
    · have hpNot255 : parentAt sup cur.val ≠ 255 := by
        intro h255
        apply hpNo
        exact UScalar.eq_of_val_eq (by rw [no_seat_val]; exact h255)
      have hpLt : p.val < n := by
        have := hwf.2.2 cur.val hcur
        rcases this with h255 | hltp
        · exact absurd h255 hpNot255
        · exact hltp
      have hpNotGe : ¬ p.val ≥ n := by omega
      have hpNeCur : p ≠ cur := fun heq => hnoself cur.val hcur (UScalar.val_eq_of_eq heq)
      simp only [hpNo, hpNotGe, hpNeCur, ↓reduceIte]
      have hstep : parentPow n sup 1 cur.val = some p.val :=
        parentPow_one_eq_some n sup cur.val (by
          change ¬ (parentAt sup cur.val = 255 ∨ p.val ≥ n); omega)
      have hpow : parentPow n sup (r + 1) cur.val = parentPow n sup r p.val := by
        have := parentPow_add n sup cur.val 1 r p.val hstep
        rwa [Nat.add_comm] at this
      rw [hpow]
      exact ih (steps + 1) p depth (by omega) hpLt

private theorem checkSupAcyclicSpec_err_preserved (seat_count : Std.U8) (sup : Array Std.U8 64#usize) :
    ∀ rem i e, i + rem = seat_count.val →
      checkSupAcyclicSpec seat_count sup (.error e) i = .error e := by
  intro rem
  induction rem with
  | zero =>
    intro i e hi
    have hge : ¬ i < seat_count.val := by omega
    unfold checkSupAcyclicSpec
    simp [hge]
  | succ r ih =>
    intro i e hi
    have hlt : i < seat_count.val := by omega
    unfold checkSupAcyclicSpec
    simp only [hlt, ↓reduceDIte]
    exact ih (i + 1) e (by omega)

private theorem checkSupAcyclicSpec_ok_iff (seat_count : Std.U8) (sup : Array Std.U8 64#usize) :
    ∀ rem i, i + rem = seat_count.val →
      (checkSupAcyclicSpec seat_count sup (.ok ()) i = .ok () ↔
        ∀ k, i ≤ k → k < seat_count.val → ∃ d, walkToRootVerdict seat_count sup (pack k) = .ok d) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < seat_count.val := by omega
    unfold checkSupAcyclicSpec
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < seat_count.val := by omega
    unfold checkSupAcyclicSpec
    simp only [hlt, ↓reduceDIte]
    cases hw : walkToRootVerdict seat_count sup (pack i) with
    | error e =>
      dsimp only
      rw [checkSupAcyclicSpec_err_preserved seat_count sup r (i + 1) e (by omega)]
      constructor
      · intro h; cases h
      · intro hall
        obtain ⟨d, hd⟩ := hall i (Nat.le_refl i) hlt
        rw [hw] at hd; cases hd
    | ok d =>
      dsimp only
      rw [ih (i + 1) (by omega)]
      constructor
      · intro hrest k hik hkn
        by_cases hkeq : k = i
        · subst hkeq; exact ⟨d, hw⟩
        · exact hrest k (by omega) hkn
      · intro hall k hik hkn
        exact hall k (by omega) hkn

private theorem checkSupAcyclicSpec_cycle_err (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (hwf : WellFormedSupervision seat_count.val sup)
    (hnoself : ∀ i, i < seat_count.val → parentAt sup i ≠ i) :
    ∀ rem i, i + rem = seat_count.val →
      (∃ k, i ≤ k ∧ k < seat_count.val ∧ parentPow seat_count.val sup seat_count.val k ≠ none) →
      checkSupAcyclicSpec seat_count sup (.ok ()) i = .error .SupervisionCycle := by
  intro rem
  induction rem with
  | zero =>
    intro i hi ⟨k, hik, hkn, _⟩
    omega
  | succ r ih =>
    intro i hi ⟨k, hik, hkn, hcyc⟩
    have hlt : i < seat_count.val := by omega
    unfold checkSupAcyclicSpec
    simp only [hlt, ↓reduceDIte]
    have hpi : (pack (ty := .U8) i).val = i := pack_u8_val (by have := hwf.2.1; omega)
    have hwt := walkToRootSpec_wf_equiv seat_count.val sup hwf hnoself
      seat_count.val 0 (pack i) 0#u8 (by omega) (by rw [hpi]; exact hlt)
    rw [hpi] at hwt
    by_cases hci : parentPow seat_count.val sup seat_count.val i = none
    · have hst1 : (walkToRootSpec seat_count.val sup (pack i) 0#u8 0#u8 0).1 = 1#u8 := hwt.1.mpr hci
      have hwok : walkToRootVerdict seat_count sup (pack i) =
          .ok (walkToRootSpec seat_count.val sup (pack i) 0#u8 0#u8 0).2 := by
        unfold walkToRootVerdict
        have h1 : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by have := hwf.1; have := hwf.2.1; omega
        have h2 : ¬ ((pack (ty := .U8) i).val ≥ seat_count.val) := by rw [hpi]; omega
        simp [h1, h2, hst1]
      rw [hwok]
      have hne : k ≠ i := fun heq => hcyc (heq ▸ hci)
      exact ih (i + 1) (by omega) ⟨k, by omega, hkn, hcyc⟩
    · have hstNe1 : (walkToRootSpec seat_count.val sup (pack i) 0#u8 0#u8 0).1 ≠ 1#u8 :=
        fun h => hci (hwt.1.mp h)
      have hst0 : (walkToRootSpec seat_count.val sup (pack i) 0#u8 0#u8 0).1 = 0#u8 :=
        hwt.2.resolve_left hstNe1
      have hwerr : walkToRootVerdict seat_count sup (pack i) = .error .SupervisionCycle := by
        unfold walkToRootVerdict
        have h1 : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by have := hwf.1; have := hwf.2.1; omega
        have h2 : ¬ ((pack (ty := .U8) i).val ≥ seat_count.val) := by rw [hpi]; omega
        simp [h1, h2, hst0]
      rw [hwerr]
      exact checkSupAcyclicSpec_err_preserved seat_count sup r (i + 1) .SupervisionCycle (by omega)

private theorem grantBoundsOk_iff (obs msg : Array Std.U64 64#usize) (invalid : Std.U64) (n : Nat) :
    ∀ rem i, i + rem = n →
      (grantBoundsOk obs msg invalid n i = true ↔
        ∀ k, i ≤ k → k < n → (arrGet obs k &&& invalid) = 0#u64 ∧ (arrGet msg k &&& invalid) = 0#u64) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < n := by omega
    unfold grantBoundsOk
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < n := by omega
    unfold grantBoundsOk
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨hiok, hrest⟩ k hik hkn
      by_cases hkeq : k = i
      · subst hkeq; exact hiok
      · exact hrest k (by omega) hkn
    · intro hall
      exact ⟨hall i (Nat.le_refl i) hlt, fun k hik hkn => hall k (by omega) hkn⟩

private theorem msgImpliesObsOk_iff (obs msg : Array Std.U64 64#usize) (n : Nat) :
    ∀ rem i, i + rem = n →
      (msgImpliesObsOk obs msg n i = true ↔
        ∀ k, i ≤ k → k < n → (arrGet msg k &&& ~~~arrGet obs k) = 0#u64) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < n := by omega
    unfold msgImpliesObsOk
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < n := by omega
    unfold msgImpliesObsOk
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨hiok, hrest⟩ k hik hkn
      by_cases hkeq : k = i
      · subst hkeq; exact hiok
      · exact hrest k (by omega) hkn
    · intro hall
      exact ⟨hall i (Nat.le_refl i) hlt, fun k hik hkn => hall k (by omega) hkn⟩

private theorem guestRulesOk_iff (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (is_guest is_gateway : Std.U64) (obs msg : Array Std.U64 64#usize)
    (gw_target : Array Std.U8 64#usize) (revoked : Std.U64) (n : Nat) :
    ∀ rem i, i + rem = n →
      (guestRulesOk seat_count sup is_guest is_gateway obs msg gw_target revoked n i = true ↔
        ∀ k, i ≤ k → k < n →
          guestRuleAtBool seat_count sup is_guest is_gateway obs msg gw_target revoked k = true) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < n := by omega
    unfold guestRulesOk
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < n := by omega
    unfold guestRulesOk
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨hiok, hrest⟩ k hik hkn
      by_cases hkeq : k = i
      · subst hkeq; exact hiok
      · exact hrest k (by omega) hkn
    · intro hall
      exact ⟨hall i (Nat.le_refl i) hlt, fun k hik hkn => hall k (by omega) hkn⟩

private theorem supAuthOk_iff (sup : Array Std.U8 64#usize) (is_guest : Std.U64)
    (obs msg : Array Std.U64 64#usize) (revoked : Std.U64) (n : Nat) :
    ∀ rem i, i + rem = n →
      (supAuthOk sup is_guest obs msg revoked n i = true ↔
        ∀ k, i ≤ k → k < n → supAuthAtBool sup is_guest obs msg revoked k = true) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < n := by omega
    unfold supAuthOk
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < n := by omega
    unfold supAuthOk
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨hiok, hrest⟩ k hik hkn
      by_cases hkeq : k = i
      · subst hkeq; exact hiok
      · exact hrest k (by omega) hkn
    · intro hall
      exact ⟨hall i (Nat.le_refl i) hlt, fun k hik hkn => hall k (by omega) hkn⟩

/-- Extracted full-policy invariants guaranteed by `validate_policy g = ok (.Ok ())`. -/
private structure PolicyValidProps (g : types.PolicyGraph) : Prop where
  acyclic : WellFormedAcyclic g.seat_count.val g.supervisors
  no_high_guest : (g.is_guest &&& ~~~validSeatMask g.seat_count.val) = 0#u64
  no_high_gateway : (g.is_gateway &&& ~~~validSeatMask g.seat_count.val) = 0#u64
  no_high_revoked : (g.revoked_mask &&& ~~~validSeatMask g.seat_count.val) = 0#u64
  no_high_grants : ∀ k, k < g.seat_count.val →
    (arrGet g.observe_grants k &&& ~~~validSeatMask g.seat_count.val) = 0#u64 ∧
    (arrGet g.message_grants k &&& ~~~validSeatMask g.seat_count.val) = 0#u64
  msg_sub_obs : ∀ k, k < g.seat_count.val →
    (arrGet g.message_grants k &&& ~~~arrGet g.observe_grants k) = 0#u64
  guest_gw_disjoint : (g.is_guest &&& g.is_gateway) = 0#u64
  no_guest_sup : ∀ k, k < g.seat_count.val →
    arrGet g.supervisors k ≠ types.NO_SEAT →
    bitAt g.is_guest (arrGet g.supervisors k).val = false
  nonguest_no_gw : ∀ k, k < g.seat_count.val →
    bitAt g.is_guest k = false → arrGet g.gateway_target k = types.NO_SEAT
  active_guest_gw : ∀ k, k < g.seat_count.val →
    bitAt g.is_guest k = true → bitAt g.revoked_mask k = false →
    let gw := arrGet g.gateway_target k
    gw.val < g.seat_count.val ∧ gw.val ≠ k ∧ bitAt g.is_gateway gw.val = true ∧
    bitAt g.revoked_mask gw.val = false ∧
    arrGet g.observe_grants k = bitOfMask gw.val ∧
    arrGet g.message_grants k = bitOfMask gw.val
  revoked_guest_gw : ∀ k, k < g.seat_count.val →
    bitAt g.is_guest k = true → bitAt g.revoked_mask k = true →
    let gwBit := bitOfMask (arrGet g.gateway_target k).val
    (arrGet g.observe_grants k &&& ~~~gwBit) = 0#u64 ∧
    (arrGet g.message_grants k &&& ~~~gwBit) = 0#u64
  active_sup_auth : ∀ k, k < g.seat_count.val →
    bitAt g.revoked_mask k = false → bitAt g.is_guest k = false →
    arrGet g.supervisors k ≠ types.NO_SEAT →
    let p := arrGet g.supervisors k
    bitAt g.revoked_mask p.val = false ∧
    bitAt (arrGet g.observe_grants k) p.val = true ∧
    bitAt (arrGet g.message_grants k) p.val = true

private theorem validateSupervisionSpec_ok_iff (seat_count : Std.U8) (sup : Array Std.U8 64#usize) :
    validateSupervisionSpec seat_count sup = .ok () ↔ WellFormedAcyclic seat_count.val sup := by
  rw [wellFormedAcyclic_iff_terminates]
  unfold validateSupervisionSpec
  constructor
  · intro h
    by_cases hsc : seat_count.val = 0 ∨ seat_count.val > 64
    · simp [hsc] at h
    simp only [hsc, ↓reduceIte] at h
    cases hb : checkSupBoundsVerdict seat_count sup with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u
      rw [hb] at h
      dsimp only at h
      have hbd0 : checkSupBoundsSpec seat_count.val sup 0#u8 0 = 0#u8 := by
        unfold checkSupBoundsVerdict at hb
        simp only [hsc, ↓reduceIte] at hb
        have hvals := checkSupBoundsSpec_values seat_count.val sup seat_count.val 0 0#u8 (by omega) (Or.inl rfl)
        rcases hvals with h0 | h1 | h2
        · exact h0
        · simp [h1] at hb
        · simp [h2] at hb
      have hallB := (checkSupBoundsSpec_zero_iff seat_count.val sup seat_count.val 0 (by omega)).mp hbd0
      have hwf : WellFormedSupervision seat_count.val sup :=
        ⟨by omega, by omega, fun i hi => (hallB i (Nat.zero_le i) hi).1⟩
      have hnoself : ∀ i, i < seat_count.val → parentAt sup i ≠ i :=
        fun i hi => (hallB i (Nat.zero_le i) hi).2
      unfold checkSupAcyclicVerdict at h
      simp only [hsc, ↓reduceIte] at h
      have hallA := (checkSupAcyclicSpec_ok_iff seat_count sup seat_count.val 0 (by omega)).mp h
      refine ⟨hwf, ?_⟩
      intro i hi
      obtain ⟨d, hd⟩ := hallA i (Nat.zero_le i) hi
      have hpi : (pack (ty := .U8) i).val = i := pack_u8_val (by omega)
      unfold walkToRootVerdict at hd
      have hge : ¬ ((pack (ty := .U8) i).val ≥ seat_count.val) := by rw [hpi]; omega
      simp only [hsc, hge, ↓reduceIte] at hd
      have hst1 : (walkToRootSpec seat_count.val sup (pack i) 0#u8 0#u8 0).1 = 1#u8 := by
        split at hd
        · assumption
        · split at hd
          · cases hd
          · split at hd <;> cases hd
      have hwt := walkToRootSpec_wf_equiv seat_count.val sup hwf hnoself
        seat_count.val 0 (pack i) 0#u8 (by omega) (by rw [hpi]; exact hi)
      rw [hpi] at hwt
      exact hwt.1.mp hst1
  · rintro ⟨hwf, hterm⟩
    have hsc : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by
      have := hwf.1; have := hwf.2.1; omega
    have hnoself : ∀ i, i < seat_count.val → parentAt sup i ≠ i := by
      intro i hi hself
      have hacyc := (wellFormedAcyclic_iff_terminates seat_count.val sup).mpr ⟨hwf, hterm⟩
      have h1 : parentPow seat_count.val sup 1 i = some i := by
        have hnot : ¬ (parentAt sup i = 255 ∨ parentAt sup i ≥ seat_count.val) := by
          have := hwf.2.1; omega
        rw [parentPow_one_eq_some seat_count.val sup i hnot, hself]
      exact hacyc.2 i hi 1 (Nat.le_refl 1) h1
    have hbd0 : checkSupBoundsSpec seat_count.val sup 0#u8 0 = 0#u8 :=
      (checkSupBoundsSpec_zero_iff seat_count.val sup seat_count.val 0 (by omega)).mpr
        (fun k _ hk => ⟨hwf.2.2 k hk, hnoself k hk⟩)
    have hbv : checkSupBoundsVerdict seat_count sup = .ok () := by
      unfold checkSupBoundsVerdict
      simp [hsc, hbd0]
    simp only [hsc, ↓reduceIte, hbv]
    unfold checkSupAcyclicVerdict
    simp only [hsc, ↓reduceIte]
    apply (checkSupAcyclicSpec_ok_iff seat_count sup seat_count.val 0 (by omega)).mpr
    intro k _ hk
    have hpk : (pack (ty := .U8) k).val = k := pack_u8_val (by have := hwf.2.1; omega)
    have hwt := walkToRootSpec_wf_equiv seat_count.val sup hwf hnoself
      seat_count.val 0 (pack k) 0#u8 (by omega) (by rw [hpk]; exact hk)
    rw [hpk] at hwt
    have hst1 : (walkToRootSpec seat_count.val sup (pack k) 0#u8 0#u8 0).1 = 1#u8 :=
      hwt.1.mpr (hterm k hk)
    refine ⟨(walkToRootSpec seat_count.val sup (pack k) 0#u8 0#u8 0).2, ?_⟩
    unfold walkToRootVerdict
    have hge : ¬ ((pack (ty := .U8) k).val ≥ seat_count.val) := by rw [hpk]; omega
    simp [hsc, hge, hst1]

private theorem validate_policy_ok_implies_props (g : types.PolicyGraph)
    (h : supervision.validate_policy g = ok (.Ok ())) : PolicyValidProps g := by
  rw [validate_policy_eq] at h
  have hv : validatePolicySpec g = .ok () := by
    cases hvs : validatePolicySpec g with
    | error e => rw [hvs] at h; simp [liftResult] at h
    | ok u => cases u; rfl
  unfold validatePolicySpec at hv
  by_cases hsc : g.seat_count.val = 0 ∨ g.seat_count.val > 64
  · simp [hsc] at hv
  simp only [hsc, ↓reduceIte] at hv
  set invalid := ~~~validSeatMask g.seat_count.val
  by_cases hhi : (g.is_guest &&& invalid) ≠ 0#u64 ∨ (g.is_gateway &&& invalid) ≠ 0#u64 ∨
      (g.revoked_mask &&& invalid) ≠ 0#u64
  · rw [ite_eq_left hhi] at hv; cases hv
  rw [ite_eq_right hhi] at hv
  have hhi1 : (g.is_guest &&& invalid) = 0#u64 := by
    by_contra hne; exact hhi (Or.inl hne)
  have hhi2 : (g.is_gateway &&& invalid) = 0#u64 := by
    by_contra hne; exact hhi (Or.inr (Or.inl hne))
  have hhi3 : (g.revoked_mask &&& invalid) = 0#u64 := by
    by_contra hne; exact hhi (Or.inr (Or.inr hne))
  cases hgb : grantBoundsOk g.observe_grants g.message_grants invalid g.seat_count.val 0
  · simp [hgb] at hv
  simp only [hgb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
  cases hsup : validateSupervisionSpec g.seat_count g.supervisors with
  | error _ => rw [hsup] at hv; cases hv
  | ok u =>
    cases u
    rw [hsup] at hv
    dsimp only at hv
    cases hmo : msgImpliesObsOk g.observe_grants g.message_grants g.seat_count.val 0
    · simp [hmo] at hv
    simp only [hmo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hgr : (g.is_guest &&& g.is_gateway) ≠ 0#u64 ∨
        (!guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
          g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0) = true
    · rw [ite_eq_left hgr] at hv; cases hv
    rw [ite_eq_right hgr] at hv
    have hgg : (g.is_guest &&& g.is_gateway) = 0#u64 := by
      by_contra hne; exact hgr (Or.inl hne)
    have hgrok : guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
        g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0 = true := by
      cases hc : guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
          g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0
      · exfalso; exact hgr (Or.inr (by simp [hc]))
      · rfl
    cases hsa : supAuthOk g.supervisors g.is_guest g.observe_grants g.message_grants
        g.revoked_mask g.seat_count.val 0
    · simp [hsa] at hv
    have hgbAll := (grantBoundsOk_iff g.observe_grants g.message_grants invalid g.seat_count.val
      g.seat_count.val 0 (by omega)).mp hgb
    have hmoAll := (msgImpliesObsOk_iff g.observe_grants g.message_grants g.seat_count.val
      g.seat_count.val 0 (by omega)).mp hmo
    have hgrAll := (guestRulesOk_iff g.seat_count g.supervisors g.is_guest g.is_gateway
      g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val
      g.seat_count.val 0 (by omega)).mp hgrok
    have hsaAll := (supAuthOk_iff g.supervisors g.is_guest g.observe_grants g.message_grants
      g.revoked_mask g.seat_count.val g.seat_count.val 0 (by omega)).mp hsa
    refine ⟨(validateSupervisionSpec_ok_iff g.seat_count g.supervisors).mp hsup,
      hhi1, hhi2, hhi3,
      fun k hk => hgbAll k (Nat.zero_le k) hk,
      fun k hk => hmoAll k (Nat.zero_le k) hk,
      hgg, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hne
      have hkgr := hgrAll k (Nat.zero_le k) hk
      unfold guestRuleAtBool at hkgr
      simp only [Bool.and_eq_true, bne_iff_ne.mpr hne, ↓reduceIte, Bool.not_eq_true'] at hkgr
      exact hkgr.1
    · intro k hk hng
      have hkgr := hgrAll k (Nat.zero_le k) hk
      unfold guestRuleAtBool at hkgr
      simp only [Bool.and_eq_true, hng, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hkgr
      exact hkgr.2
    · intro k hk hgu hrev
      have hkgr := hgrAll k (Nat.zero_le k) hk
      unfold guestRuleAtBool at hkgr
      simp only [Bool.and_eq_true, hgu, hrev, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at hkgr
      have hpk : (pack (ty := .U8) k).val = k := pack_u8_val (by omega)
      have hne : (arrGet g.gateway_target k).val ≠ k := by
        intro heq
        exact hkgr.2.1.1.1.1.2 (UScalar.eq_of_val_eq (by rw [hpk]; exact heq))
      exact ⟨hkgr.2.1.1.1.1.1, hne, hkgr.2.1.1.1.2, hkgr.2.1.1.2, hkgr.2.1.2, hkgr.2.2⟩
    · intro k hk hgu hrev
      have hkgr := hgrAll k (Nat.zero_le k) hk
      unfold guestRuleAtBool at hkgr
      simp only [Bool.and_eq_true, hgu, hrev, ↓reduceIte, beq_iff_eq] at hkgr
      exact hkgr.2
    · intro k hk hrev hng hne
      have hksa := hsaAll k (Nat.zero_le k) hk
      unfold supAuthAtBool at hksa
      simp only [hrev, hng, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        bne_iff_ne.mpr hne, Bool.and_eq_true, Bool.not_eq_true'] at hksa
      exact ⟨hksa.1.1, hksa.1.2, hksa.2⟩

private theorem walkEscSpec_preserved (g : types.PolicyGraph) :
    ∀ rem step (hops : Array Std.U8 64#usize) (cur len status : Std.U8),
      step + rem = g.seat_count.val → status ≠ 0#u8 →
      walkEscSpec g hops cur len status step = (hops, len, status) := by
  intro rem
  induction rem with
  | zero =>
    intro step hops cur len status hi _
    have hge : ¬ step < g.seat_count.val := by omega
    unfold walkEscSpec
    simp [hge]
  | succ r ih =>
    intro step hops cur len status hi hne
    have hlt : step < g.seat_count.val := by omega
    unfold walkEscSpec
    simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (step + 1) hops cur len status (by omega) hne

private theorem walkEscSpec_valid (g : types.PolicyGraph) (hp : PolicyValidProps g) :
    ∀ rem step (hops : Array Std.U8 64#usize) (cur len : Std.U8),
      step + rem = g.seat_count.val →
      len.val = step →
      ActiveSeat g cur.val →
      bitAt g.is_guest cur.val = false →
      parentPow g.seat_count.val g.supervisors rem cur.val = none →
      let res := walkEscSpec g hops cur len 0#u8 step
      res.2.2 = 1#u8 ∧
      len.val + 1 ≤ res.2.1.val ∧ res.2.1.val ≤ g.seat_count.val ∧
      (∀ j, j < len.val → arrGet res.1 j = arrGet hops j) ∧
      (∀ k, k < res.2.1.val - len.val →
        parentPow g.seat_count.val g.supervisors k cur.val =
          some (arrGet res.1 (len.val + k)).val ∧
        ActiveSeat g (arrGet res.1 (len.val + k)).val ∧
        bitAt g.is_guest (arrGet res.1 (len.val + k)).val = false) ∧
      (∀ k, k + 1 < res.2.1.val - len.val →
        arrGet res.1 (len.val + k + 1) = arrGet g.supervisors (arrGet res.1 (len.val + k)).val) ∧
      arrGet g.supervisors (arrGet res.1 (res.2.1.val - 1)).val = types.NO_SEAT := by
  intro rem
  induction rem with
  | zero =>
    intro step hops cur len _ _ _ _ hnone
    simp [parentPow] at hnone
  | succ r ih =>
    intro step hops cur len hi hlenEq hact hng hnone
    have hlt : step < g.seat_count.val := by omega
    have hsc64 : g.seat_count.val ≤ 64 := hp.acyclic.1.2.1
    have hlen1Val : (pack (ty := .U8) (len.val + 1)).val = len.val + 1 := pack_u8_val (by omega)
    have hcastLen : (UScalar.cast .Usize len).val = len.val := U8.cast_Usize_val_eq len
    unfold walkEscSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    set hops1 := hops.set (UScalar.cast .Usize len) cur
    set len1 : Std.U8 := pack (len.val + 1)
    set p := arrGet g.supervisors cur.val
    have hhops1_self : arrGet hops1 len.val = cur := by
      have h := arrGet_set_eq hops (UScalar.cast .Usize len) cur (by simp [hcastLen]; omega)
      rwa [hcastLen] at h
    have hhops1_prev : ∀ j, j < len.val → arrGet hops1 j = arrGet hops j := by
      intro j hj
      exact arrGet_set_ne hops (UScalar.cast .Usize len) j cur (by rw [hcastLen]; omega)
    by_cases hpNo : p = types.NO_SEAT
    · simp only [hpNo, ↓reduceIte]
      rw [walkEscSpec_preserved g r (step + 1) hops1 cur len1 1#u8 (by omega) (by decide)]
      refine ⟨rfl, Nat.le_of_eq hlen1Val.symm, by rw [hlen1Val]; omega, hhops1_prev, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by rw [hlen1Val] at hk; omega
        subst hk0
        simp [parentPow, hhops1_self, hact, hng]
      · intro k hk
        rw [hlen1Val] at hk; omega
      · have hsub : len1.val - 1 = len.val := by rw [hlen1Val]; omega
        rw [hsub, hhops1_self]
        exact hpNo
    · have hpNot255 : parentAt g.supervisors cur.val ≠ 255 := fun h255 =>
        hpNo (UScalar.eq_of_val_eq (by rw [no_seat_val]; exact h255))
      have hpLt : p.val < g.seat_count.val := by
        rcases hp.acyclic.1.2.2 cur.val hact.2.2.1 with h255 | hltp
        · exact absurd h255 hpNot255
        · exact hltp
      have hpNotGe : ¬ p.val ≥ g.seat_count.val := by omega
      have hpNeCur : p ≠ cur := by
        intro heq
        have h1 : parentPow g.seat_count.val g.supervisors 1 cur.val = some cur.val := by
          have hnot : ¬ (parentAt g.supervisors cur.val = 255 ∨ parentAt g.supervisors cur.val ≥ g.seat_count.val) := by
            change ¬ (parentAt g.supervisors cur.val = 255 ∨ p.val ≥ g.seat_count.val); omega
          have hval : parentAt g.supervisors cur.val = cur.val := UScalar.val_eq_of_eq heq
          rw [parentPow_one_eq_some g.seat_count.val g.supervisors cur.val hnot, hval]
        exact hp.acyclic.2 cur.val hact.2.2.1 1 (Nat.le_refl 1) h1
      have hpg : bitAt g.is_guest p.val = false := hp.no_guest_sup cur.val hact.2.2.1 hpNo
      have hpAuth := hp.active_sup_auth cur.val hact.2.2.1 hact.2.2.2 hng hpNo
      have hpRev : bitAt g.revoked_mask p.val = false := hpAuth.1
      have hpObs : bitAt (arrGet g.observe_grants cur.val) p.val = true := hpAuth.2.1
      have hpMsg : bitAt (arrGet g.message_grants cur.val) p.val = true := hpAuth.2.2
      have hpAct : ActiveSeat g p.val := ⟨hact.1, hact.2.1, hpLt, hpRev⟩
      simp only [hpNo, hpNotGe, hpNeCur, hpg, hpRev, hpObs, hpMsg,
        Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hstep1 : parentPow g.seat_count.val g.supervisors 1 cur.val = some p.val :=
        parentPow_one_eq_some g.seat_count.val g.supervisors cur.val (by
          change ¬ (parentAt g.supervisors cur.val = 255 ∨ p.val ≥ g.seat_count.val); omega)
      have hnone' : parentPow g.seat_count.val g.supervisors r p.val = none := by
        have hadd := parentPow_add g.seat_count.val g.supervisors cur.val 1 r p.val hstep1
        rw [Nat.add_comm] at hadd
        rw [← hadd]
        exact hnone
      have hrec := ih (step + 1) hops1 p len1 (by omega) (by rw [hlen1Val]; omega) hpAct hpg hnone'
      rcases hrec with ⟨hst, hlo, hhi, hprev, hpowAll, hedgeAll, hroot⟩
      refine ⟨hst, by rw [hlen1Val] at hlo; omega, hhi, ?_, ?_, ?_, hroot⟩
      · intro j hj
        rw [hprev j (by rw [hlen1Val]; omega), hhops1_prev j hj]
      · intro k hk
        cases k with
        | zero =>
          have hself : arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 len.val = cur := by
            rw [hprev len.val (by rw [hlen1Val]; omega), hhops1_self]
          simp [parentPow, hself, hact, hng]
        | succ k' =>
          have hk' : k' < (walkEscSpec g hops1 p len1 0#u8 (step + 1)).2.1.val - len1.val := by
            rw [hlen1Val]; omega
          have hsub := hpowAll k' hk'
          have hidx : len.val + (k' + 1) = len1.val + k' := by rw [hlen1Val]; omega
          rw [hidx]
          refine ⟨?_, hsub.2.1, hsub.2.2⟩
          have hadd := parentPow_add g.seat_count.val g.supervisors cur.val 1 k' p.val hstep1
          rw [Nat.add_comm] at hadd
          rw [hadd]
          exact hsub.1
      · intro k hk
        cases k with
        | zero =>
          have h0 : arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 len.val = cur := by
            rw [hprev len.val (by rw [hlen1Val]; omega), hhops1_self]
          have h1eq : (arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 len1.val).val = p.val := by
            have := (hpowAll 0 (by omega)).1
            simp only [parentPow, Nat.add_zero, Option.some.injEq] at this
            exact this.symm
          have hidx0 : len.val + 0 = len.val := Nat.add_zero len.val
          have hidx1 : len.val + 0 + 1 = len1.val := by omega
          have h1 : arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 len1.val = p :=
            UScalar.eq_of_val_eq h1eq
          calc
            arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 (len.val + 0 + 1)
                = arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 len1.val :=
                  congrArg (arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1) hidx1
            _ = p := h1
            _ = arrGet g.supervisors cur.val := rfl
            _ = arrGet g.supervisors (arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 len.val).val :=
                  congrArg (fun x : Std.U8 => arrGet g.supervisors x.val) h0.symm
            _ = arrGet g.supervisors (arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 (len.val + 0)).val :=
                  congrArg (fun k => arrGet g.supervisors (arrGet (walkEscSpec g hops1 p len1 0#u8 (step + 1)).1 k).val) hidx0.symm
        | succ k' =>
          have hk' : k' + 1 < (walkEscSpec g hops1 p len1 0#u8 (step + 1)).2.1.val - len1.val := by
            rw [hlen1Val]; omega
          have hidx1 : len.val + (k' + 1) + 1 = len1.val + k' + 1 := by rw [hlen1Val]; omega
          have hidx0 : len.val + (k' + 1) = len1.val + k' := by rw [hlen1Val]; omega
          rw [hidx1, hidx0]
          exact hedgeAll k' hk'

/-! ## Exported FSPEC-001 Theorems (`CP-VIS-001`..`CP-VIS-004`) -/

/-- `CP-VIS-001`: Default deny, unified caller precedence, and exact observe mask semantics. -/
theorem default_deny (g : types.PolicyGraph) (c : Std.U8) :
    visibility.effective_observe_mask g c = liftResult id (effectiveObserveSpec g c) ∧
    ((g.seat_count.val = 0 ∨ g.seat_count.val > 64) →
      visibility.effective_observe_mask g c = ok (.Err .SeatCountOutOfBounds)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val ≥ g.seat_count.val →
      visibility.effective_observe_mask g c = ok (.Err .CallerUnknown)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val < g.seat_count.val →
      bitAt g.revoked_mask c.val = true →
      visibility.effective_observe_mask g c = ok (.Err .Revoked)) ∧
    (ActiveSeat g c.val →
      ∃ m, visibility.effective_observe_mask g c = ok (.Ok m) ∧
        (∀ t, bitAt m t = true ↔ ActiveAuth g c.val t) ∧
        (bitAt g.is_guest c.val = false → ∀ t, t ≠ c.val →
          (bitAt m t = true ↔ t < g.seat_count.val ∧ bitAt g.revoked_mask t = false ∧
            bitAt (arrGet g.observe_grants c.val) t = true)) ∧
        (bitAt g.is_guest c.val = true → ∀ t, t ≠ c.val →
          (bitAt m t = true ↔ t = (arrGet g.gateway_target c.val).val ∧ t < g.seat_count.val ∧
            bitAt g.is_gateway t = true ∧ bitAt g.revoked_mask t = false ∧
            bitAt (arrGet g.observe_grants c.val) t = true)) ∧
        (arrGet g.observe_grants c.val = 0#u64 → m = bitOfMask c.val)) := by
  refine ⟨effective_observe_mask_eq g c, ?_, ?_, ?_, ?_⟩
  · intro hsc
    rw [effective_observe_mask_eq, effectiveObserveSpec, checkCallerSpec]
    simp [hsc, liftResult]
  · intro h1 h64 hcu
    rw [effective_observe_mask_eq, effectiveObserveSpec, checkCallerSpec]
    have hnot : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    simp [hnot, hcu, liftResult]
  · intro h1 h64 hlt hrev
    rw [effective_observe_mask_eq, effectiveObserveSpec, checkCallerSpec]
    have hnot1 : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hnot2 : ¬ (c.val ≥ g.seat_count.val) := by omega
    simp [hnot1, hnot2, hrev, liftResult]
  · intro hact
    have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
    refine ⟨effectiveObserveRaw g c, ?_, effectiveObserveRaw_bit_iff g c hact, ?_, ?_, ?_⟩
    · rw [effective_observe_mask_eq, effectiveObserveSpec, hcc]; rfl
    · intro hng t hne
      rw [effectiveObserveRaw_bit_iff g c hact t]
      unfold ActiveAuth
      simp [hng, hne]
    · intro hgu t hne
      rw [effectiveObserveRaw_bit_iff g c hact t]
      unfold ActiveAuth
      simp only [hgu, ↓reduceIte, hne, false_or]
      constructor
      · rintro ⟨htsc, hrev, rfl, _, hisgw, hobs⟩
        exact ⟨rfl, htsc, hisgw, hrev, hobs⟩
      · rintro ⟨rfl, htsc, hisgw, hrev, hobs⟩
        exact ⟨htsc, hrev, rfl, hne, hisgw, hobs⟩
    · intro hzero
      apply u64_eq_of_bitAt
      intro j hj64
      have hbit := effectiveObserveRaw_bit_iff g c hact j
      rw [bitAt_bitOfMask]
      by_cases hjc : j = c.val
      · subst hjc
        have htr : ActiveAuth g c.val c.val := ⟨hact.2.2.1, hact.2.2.2, Or.inl rfl⟩
        simp [hj64, hbit.mpr htr]
      · have hf : ¬ ActiveAuth g c.val j := by
          unfold ActiveAuth
          rw [hzero]
          cases bitAt g.is_guest c.val <;> simp [hjc]
        have hbf : bitAt (effectiveObserveRaw g c) j = false :=
          Bool.eq_false_iff.mpr (fun ht => hf (hbit.mp ht))
        simp [hjc, hbf]

/-- `CP-VIS-002`: Visibility soundness of `can_observe` and every field of `project_view`. -/
theorem projection_sound (g : types.PolicyGraph) (c t : Std.U8) :
    visibility.can_observe g c t = liftResult id (canObserveSpec g c t) ∧
    ((g.seat_count.val = 0 ∨ g.seat_count.val > 64) →
      visibility.can_observe g c t = ok (.Err .SeatCountOutOfBounds)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val ≥ g.seat_count.val →
      visibility.can_observe g c t = ok (.Err .CallerUnknown)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val < g.seat_count.val →
      bitAt g.revoked_mask c.val = true →
      visibility.can_observe g c t = ok (.Err .Revoked)) ∧
    (ActiveSeat g c.val →
      ∃ m, visibility.effective_observe_mask g c = ok (.Ok m) ∧
        visibility.can_observe g c t = ok (.Ok (bitAt m t.val)) ∧
        ((t.val ≥ g.seat_count.val ∨ bitAt g.revoked_mask t.val = true ∨ ¬ ActiveAuth g c.val t.val) →
          visibility.can_observe g c t = ok (.Ok false))) ∧
    (∀ v, visibility.project_view g c = ok (.Ok v) →
      (∀ x : Std.U8, (bitAt v.visible_mask x.val = true ∨ bitAt v.peer_mask x.val = true ∨
          bitAt v.messageable_mask x.val = true) →
        ActiveSeat g x.val ∧ visibility.can_observe g c x = ok (.Ok true)) ∧
      (∀ k, k < v.guide_peer_count.val →
        ActiveSeat g (arrGet v.guide_peers k).val ∧
        visibility.can_observe g c (arrGet v.guide_peers k) = ok (.Ok true)) ∧
      (v.supervisor ≠ types.NO_SEAT →
        ActiveSeat g v.supervisor.val ∧ visibility.can_observe g c v.supervisor = ok (.Ok true)) ∧
      (v.gateway ≠ types.NO_SEAT →
        ActiveSeat g v.gateway.val ∧ visibility.can_observe g c v.gateway = ok (.Ok true))) := by
  refine ⟨can_observe_eq g c t, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsc
    rw [can_observe_eq, canObserveSpec, effectiveObserveSpec, checkCallerSpec]
    simp [hsc, liftResult]
  · intro h1 h64 hcu
    rw [can_observe_eq, canObserveSpec, effectiveObserveSpec, checkCallerSpec]
    have hnot : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    simp [hnot, hcu, liftResult]
  · intro h1 h64 hlt hrev
    rw [can_observe_eq, canObserveSpec, effectiveObserveSpec, checkCallerSpec]
    have hnot1 : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hnot2 : ¬ (c.val ≥ g.seat_count.val) := by omega
    simp [hnot1, hnot2, hrev, liftResult]
  · intro hact
    have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
    refine ⟨effectiveObserveRaw g c, ?_, ?_, ?_⟩
    · rw [effective_observe_mask_eq, effectiveObserveSpec, hcc]; rfl
    · rw [can_observe_eq, canObserveSpec, effectiveObserveSpec, hcc]; rfl
    · intro hbad
      rw [can_observe_eq, canObserveSpec, effectiveObserveSpec, hcc]
      have hf : bitAt (effectiveObserveRaw g c) t.val = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have ha := (effectiveObserveRaw_bit_iff g c hact t.val).mp ht
        rcases hbad with hoob | hrev | hna
        · exact absurd ha.1 (by omega)
        · have hrevF := ha.2.1; rw [hrev] at hrevF; cases hrevF
        · exact hna ha
      simp [hf, liftResult]
  · intro v hv
    rw [project_view_eq] at hv
    have hcc : checkCallerSpec g c = .ok () ∧ v = projectViewRaw g c := by
      unfold projectViewSpec at hv
      cases hc : checkCallerSpec g c with
      | error e => rw [hc] at hv; simp [liftResult] at hv
      | ok u => cases u; rw [hc] at hv; simp [liftResult] at hv; exact ⟨rfl, hv.symm⟩
    obtain ⟨hcc, rfl⟩ := hcc
    have hact : ActiveSeat g c.val := (checkCallerSpec_ok_iff g c).mp hcc
    have hvis_ok : ∀ x : Std.U8, bitAt (effectiveObserveRaw g c) x.val = true →
        ActiveSeat g x.val ∧ visibility.can_observe g c x = ok (.Ok true) := by
      intro x hx
      have ha := (effectiveObserveRaw_bit_iff g c hact x.val).mp hx
      refine ⟨⟨hact.1, hact.2.1, ha.1, ha.2.1⟩, ?_⟩
      rw [can_observe_eq, canObserveSpec, effectiveObserveSpec, hcc]
      simp [hx, liftResult]
    have hpeer_sub : ∀ j, bitAt (projectViewRaw g c).peer_mask j = true →
        bitAt (effectiveObserveRaw g c) j = true := by
      intro j hj
      unfold projectViewRaw at hj
      dsimp only at hj
      cases hgu : bitAt g.is_guest c.val
      · simp only [hgu, Bool.false_eq_true, ↓reduceIte, bitAt_and, Bool.and_eq_true] at hj
        exact hj.1.1
      · simp [hgu] at hj
    have hmsg_sub : ∀ j, bitAt (projectViewRaw g c).messageable_mask j = true →
        bitAt (effectiveObserveRaw g c) j = true := by
      intro j hj
      unfold projectViewRaw effectiveMessageRaw at hj
      dsimp only at hj
      simp only [bitAt_and, Bool.and_eq_true] at hj
      exact hj.1.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hvx | hpx | hmx
      · exact hvis_ok x hvx
      · exact hvis_ok x (hpeer_sub x.val hpx)
      · exact hvis_ok x (hmsg_sub x.val hmx)
    · intro k hk
      have hcp := collectPeersSpec_props (projectViewRaw g c).peer_mask
      have hgpEq : (projectViewRaw g c).guide_peers =
          (collectPeersSpec (projectViewRaw g c).peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).1 := by
        unfold projectViewRaw; rfl
      have hgcEq : (projectViewRaw g c).guide_peer_count =
          (collectPeersSpec (projectViewRaw g c).peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.2 := by
        unfold projectViewRaw; rfl
      have hgcLe6 : (projectViewRaw g c).guide_peer_count.val ≤ 6 := by
        rw [hgcEq, hcp.2.1]; exact Nat.min_le_right _ _
      have hk6 : k < 6 := by omega
      have hmem : (arrGet (projectViewRaw g c).guide_peers k).val ∈ maskBits (projectViewRaw g c).peer_mask := by
        have hkk := hcp.2.2 k hk6
        rw [hgcEq] at hk
        simp only [hk, ↓reduceDIte] at hkk
        rw [hgpEq, hkk]
        have hlen : k < (maskBits (projectViewRaw g c).peer_mask).length := by
          have := hcp.2.1
          unfold popcount64 at this
          omega
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        exact List.mem_iff_getElem.mpr ⟨k, hlen, rfl⟩
      exact hvis_ok _ (hpeer_sub _ ((mem_maskBits _ _).mp hmem).2)
    · intro hne
      unfold projectViewRaw at hne ⊢
      dsimp only at hne ⊢
      cases hgu : bitAt g.is_guest c.val
      · simp only [hgu, Bool.false_eq_true, ↓reduceIte] at hne
        simp only [Bool.false_eq_true, ↓reduceIte]
        split at hne
        · rename_i hcond
          rw [ite_eq_left hcond]
          exact hvis_ok _ hcond.2.2
        · exact absurd rfl hne
      · simp [hgu] at hne
    · intro hne
      unfold projectViewRaw at hne ⊢
      dsimp only at hne ⊢
      cases hgu : bitAt g.is_guest c.val
      · simp [hgu] at hne
      · simp only [hgu, ↓reduceIte] at hne
        simp only [↓reduceIte]
        split at hne
        · rename_i hcond
          rw [ite_eq_left hcond]
          exact hvis_ok _ hcond.2.2.2.2
        · exact absurd rfl hne

/-- `CP-VIS-003`: Visibility & peer completeness, canonical ascending guide peer selection. -/
theorem projection_complete (g : types.PolicyGraph) (c : Std.U8) :
    visibility.project_view g c = liftResult id (projectViewSpec g c) ∧
    (ActiveSeat g c.val →
      ∃ v, visibility.project_view g c = ok (.Ok v) ∧
        v.caller = c ∧
        v.caller_is_guest = bitAt g.is_guest c.val ∧
        visibility.effective_observe_mask g c = ok (.Ok v.visible_mask) ∧
        routing.effective_message_mask g c = ok (.Ok v.messageable_mask) ∧
        (bitAt g.is_guest c.val = false →
          v.gateway = types.NO_SEAT ∧
          v.supervisor = (let p := arrGet g.supervisors c.val
            if p.val < g.seat_count.val ∧ p ≠ c ∧ bitAt v.visible_mask p.val then p else types.NO_SEAT) ∧
          v.peer_mask = (v.visible_mask &&& ~~~bitOfMask c.val) &&& ~~~bitOfMask v.supervisor.val) ∧
        (bitAt g.is_guest c.val = true →
          v.supervisor = types.NO_SEAT ∧
          v.gateway = (let gw := arrGet g.gateway_target c.val
            if gw.val < g.seat_count.val ∧ gw ≠ c ∧ bitAt g.is_gateway gw.val ∧
               bitAt g.revoked_mask gw.val = false ∧ bitAt v.visible_mask gw.val
            then gw else types.NO_SEAT) ∧
          v.peer_mask = 0#u64) ∧
        v.visible_peer_count.val = popcount64 v.peer_mask ∧
        v.peers_truncated = decide (v.visible_peer_count.val > 6) ∧
        v.guide_peer_count.val = min v.visible_peer_count.val 6 ∧
        (∀ k, k < 6 →
          if k < v.guide_peer_count.val then (arrGet v.guide_peers k).val = (maskBits v.peer_mask)[k]!
          else arrGet v.guide_peers k = types.NO_SEAT) ∧
        (∀ a b, a < b → b < v.guide_peer_count.val →
          (arrGet v.guide_peers a).val < (arrGet v.guide_peers b).val)) := by
  refine ⟨project_view_eq g c, ?_⟩
  intro hact
  have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
  let v := projectViewRaw g c
  have hpv : visibility.project_view g c = ok (.Ok v) := by
    rw [project_view_eq, projectViewSpec, hcc]; rfl
  have hcp := collectPeersSpec_props v.peer_mask
  have hgpEq : v.guide_peers =
      (collectPeersSpec v.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).1 := by
    unfold v projectViewRaw; rfl
  have hvcEq : v.visible_peer_count =
      (collectPeersSpec v.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.1 := by
    unfold v projectViewRaw; rfl
  have hgcEq : v.guide_peer_count =
      (collectPeersSpec v.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.2 := by
    unfold v projectViewRaw; rfl
  refine ⟨v, hpv, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effective_observe_mask_eq, effectiveObserveSpec, hcc]; rfl
  · rw [effective_message_mask_eq, effectiveMessageSpec, effectiveObserveSpec, hcc]; rfl
  · intro hng
    unfold v projectViewRaw
    simp [hng]
  · intro hgu
    unfold v projectViewRaw
    simp [hgu]
  · rw [hvcEq]; exact hcp.1
  · unfold v projectViewRaw
    dsimp only
    simp [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]
  · rw [hgcEq, hvcEq, hcp.1, hcp.2.1]
  · intro k hk6
    have hkk := hcp.2.2 k hk6
    rw [hgcEq, hgpEq]
    by_cases hlt : k < (collectPeersSpec v.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.2.val
    · simp only [hlt, ↓reduceDIte] at hkk
      simp only [hlt, ↓reduceIte]
      exact hkk
    · simp only [hlt, ↓reduceDIte] at hkk
      simp only [hlt, ↓reduceIte]
      exact hkk
  · intro a b hab hb
    have hgcLe6 : v.guide_peer_count.val ≤ 6 := by
      rw [hgcEq, hcp.2.1]; exact Nat.min_le_right _ _
    have ha6 : a < 6 := by omega
    have hb6 : b < 6 := by omega
    have ha_eq := hcp.2.2 a ha6
    have hb_eq := hcp.2.2 b hb6
    rw [hgcEq] at hb
    have ha_lt : a < (collectPeersSpec v.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.2.val := by omega
    simp only [ha_lt, ↓reduceDIte] at ha_eq
    simp only [hb, ↓reduceDIte] at hb_eq
    rw [hgpEq, ha_eq, hb_eq]
    have hblen : b < (maskBits v.peer_mask).length := by
      have := hcp.2.1; unfold popcount64 at this; omega
    have halen : a < (maskBits v.peer_mask).length := by omega
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem halen,
      List.getElem?_eq_getElem hblen]
    have hpw := List.pairwise_iff_getElem.mp (maskBits_pairwise_lt v.peer_mask)
    exact hpw a b halen hblen hab

/-- `CP-VIS-004`: Strong index-independent hidden-graph noninterference (plus `phi = id` corollary). -/
theorem hidden_graph_noninterference (g1 g2 : types.PolicyGraph) (c1 c2 : Std.U8) (phi : Nat → Nat)
    (hlow : LowEq g1 g2 c1 c2 phi) :
    ∃ v1 v2, visibility.project_view g1 c1 = ok (.Ok v1) ∧
      visibility.project_view g2 c2 = ok (.Ok v2) ∧
      v1.caller_is_guest = v2.caller_is_guest ∧
      v1.visible_peer_count = v2.visible_peer_count ∧
      v1.peers_truncated = v2.peers_truncated ∧
      v1.guide_peer_count = v2.guide_peer_count ∧
      (v1.supervisor = types.NO_SEAT ↔ v2.supervisor = types.NO_SEAT) ∧
      (v1.supervisor ≠ types.NO_SEAT → v2.supervisor.val = phi v1.supervisor.val) ∧
      (v1.gateway = types.NO_SEAT ↔ v2.gateway = types.NO_SEAT) ∧
      (v1.gateway ≠ types.NO_SEAT → v2.gateway.val = phi v1.gateway.val) ∧
      maskBits v2.visible_mask = (maskBits v1.visible_mask).map phi ∧
      maskBits v2.peer_mask = (maskBits v1.peer_mask).map phi ∧
      maskBits v2.messageable_mask = (maskBits v1.messageable_mask).map phi ∧
      (∀ k, k < v1.guide_peer_count.val →
        (arrGet v2.guide_peers k).val = phi (arrGet v1.guide_peers k).val) ∧
      (∀ t1 t2 : Std.U8, ActiveAuth g1 c1.val t1.val → t2.val = phi t1.val →
        (∀ m, routing.check_route g1 c1 t1 = ok (.Ok ⟨c1, t1, m⟩) ↔
          routing.check_route g2 c2 t2 = ok (.Ok ⟨c2, t2, m⟩)) ∧
        (∀ e, routing.check_route g1 c1 t1 = ok (.Err e) ↔
          routing.check_route g2 c2 t2 = ok (.Err e))) ∧
      (∀ t1 t2 : Std.U8, ¬ ActiveAuth g1 c1.val t1.val → ¬ ActiveAuth g2 c2.val t2.val →
        routing.check_route g1 c1 t1 = ok (.Err .AccessDenied) ∧
        routing.check_route g2 c2 t2 = ok (.Err .AccessDenied)) ∧
      (phi = id → c1 = c2 →
        visibility.project_view g1 c1 = visibility.project_view g2 c2 ∧
        ∀ t, routing.check_route g1 c1 t = routing.check_route g2 c2 t) := by
  have hc1_auth : ActiveAuth g1 c1.val c1.val :=
    ⟨hlow.active1.2.2.1, hlow.active1.2.2.2, Or.inl rfl⟩
  have hphi_inj : ∀ a b, ActiveAuth g1 c1.val a → ActiveAuth g1 c1.val b → phi a = phi b → a = b := by
    intro a b ha hb heq
    rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd heq (Nat.ne_of_lt (hlow.phi_mono a b ha hb hlt))
    · rfl
    · exact absurd heq (Nat.ne_of_gt (hlow.phi_mono b a hb ha hgt))
  have hcc1 : checkCallerSpec g1 c1 = .ok () := (checkCallerSpec_ok_iff g1 c1).mpr hlow.active1
  have hcc2 : checkCallerSpec g2 c2 = .ok () := (checkCallerSpec_ok_iff g2 c2).mpr hlow.active2
  let v1 := projectViewRaw g1 c1
  let v2 := projectViewRaw g2 c2
  have hpv1 : visibility.project_view g1 c1 = ok (.Ok v1) := by
    rw [project_view_eq, projectViewSpec, hcc1]; rfl
  have hpv2 : visibility.project_view g2 c2 = ok (.Ok v2) := by
    rw [project_view_eq, projectViewSpec, hcc2]; rfl
  have hvis1 : ∀ t, bitAt v1.visible_mask t = true ↔ ActiveAuth g1 c1.val t :=
    effectiveObserveRaw_bit_iff g1 c1 hlow.active1
  have hvis2 : ∀ u, bitAt v2.visible_mask u = true ↔ ActiveAuth g2 c2.val u :=
    effectiveObserveRaw_bit_iff g2 c2 hlow.active2
  have hvis_map : maskBits v2.visible_mask = (maskBits v1.visible_mask).map phi := by
    apply maskBits_map_of_order_iso v1.visible_mask v2.visible_mask phi
    · intro a b _ _ ha hb hlt
      exact hlow.phi_mono a b ((hvis1 a).mp ha) ((hvis1 b).mp hb) hlt
    · intro t _ ht
      have ha2 := hlow.phi_maps_auth t ((hvis1 t).mp ht)
      exact ⟨by have := hlow.active2.2.1; have := ha2.1; omega, (hvis2 (phi t)).mpr ha2⟩
    · intro u _ hu
      obtain ⟨t, ha1, rfl⟩ := hlow.phi_surj_auth u ((hvis2 u).mp hu)
      exact ⟨t, by have := hlow.active1.2.1; have := ha1.1; omega, (hvis1 t).mpr ha1, rfl⟩
  have hmsg1 : ∀ t, bitAt v1.messageable_mask t = true ↔
      ActiveAuth g1 c1.val t ∧ bitAt (arrGet g1.message_grants c1.val) t = true ∧ t ≠ c1.val := by
    intro t
    change bitAt ((v1.visible_mask &&& arrGet g1.message_grants c1.val) &&& ~~~bitOfMask c1.val) t = true ↔ _
    simp only [bitAt_and, bitAt_not, bitAt_bitOfMask, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, hvis1]
    constructor
    · rintro ⟨⟨ha, hmg⟩, ht64, hne⟩
      exact ⟨ha, hmg, fun heq => hne ⟨ht64, heq⟩⟩
    · rintro ⟨ha, hmg, hne⟩
      have ht64 : t < 64 := by have := hlow.active1.2.1; have := ha.1; omega
      exact ⟨⟨ha, hmg⟩, ht64, fun ⟨_, heq⟩ => hne heq⟩
  have hmsg2 : ∀ u, bitAt v2.messageable_mask u = true ↔
      ActiveAuth g2 c2.val u ∧ bitAt (arrGet g2.message_grants c2.val) u = true ∧ u ≠ c2.val := by
    intro u
    change bitAt ((v2.visible_mask &&& arrGet g2.message_grants c2.val) &&& ~~~bitOfMask c2.val) u = true ↔ _
    simp only [bitAt_and, bitAt_not, bitAt_bitOfMask, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, hvis2]
    constructor
    · rintro ⟨⟨ha, hmg⟩, hu64, hne⟩
      exact ⟨ha, hmg, fun heq => hne ⟨hu64, heq⟩⟩
    · rintro ⟨ha, hmg, hne⟩
      have hu64 : u < 64 := by have := hlow.active2.2.1; have := ha.1; omega
      exact ⟨⟨ha, hmg⟩, hu64, fun ⟨_, heq⟩ => hne heq⟩
  have hmsg_map : maskBits v2.messageable_mask = (maskBits v1.messageable_mask).map phi := by
    apply maskBits_map_of_order_iso v1.messageable_mask v2.messageable_mask phi
    · intro a b _ _ ha hb hlt
      exact hlow.phi_mono a b ((hmsg1 a).mp ha).1 ((hmsg1 b).mp hb).1 hlt
    · intro t _ ht
      obtain ⟨ha1, hmg1, hne1⟩ := (hmsg1 t).mp ht
      have ha2 := hlow.phi_maps_auth t ha1
      have hmg2 : bitAt (arrGet g2.message_grants c2.val) (phi t) = true := by
        rw [← hlow.same_message_grants t ha1]; exact hmg1
      have hne2 : phi t ≠ c2.val := fun heq =>
        hne1 (hphi_inj t c1.val ha1 hc1_auth (heq.trans hlow.phi_caller.symm))
      exact ⟨by have := hlow.active2.2.1; have := ha2.1; omega, (hmsg2 (phi t)).mpr ⟨ha2, hmg2, hne2⟩⟩
    · intro u _ hu
      obtain ⟨ha2, hmg2, hne2⟩ := (hmsg2 u).mp hu
      obtain ⟨t, ha1, rfl⟩ := hlow.phi_surj_auth u ha2
      have hmg1 : bitAt (arrGet g1.message_grants c1.val) t = true := by
        rw [hlow.same_message_grants t ha1]; exact hmg2
      have hne1 : t ≠ c1.val := fun heq => hne2 (by rw [heq, hlow.phi_caller])
      exact ⟨t, by have := hlow.active1.2.1; have := ha1.1; omega, (hmsg1 t).mpr ⟨ha1, hmg1, hne1⟩, rfl⟩
  have hsup_rel : (v1.supervisor = types.NO_SEAT ↔ v2.supervisor = types.NO_SEAT) ∧
      (v1.supervisor ≠ types.NO_SEAT → v2.supervisor.val = phi v1.supervisor.val) := by
    cases hgu1 : bitAt g1.is_guest c1.val
    · have hgu2 : bitAt g2.is_guest c2.val = false := by rw [← hlow.same_guest, hgu1]
      have hss := hlow.same_supervisor hgu1
      set s1 := arrGet g1.supervisors c1.val
      set s2 := arrGet g2.supervisors c2.val
      have hv1s : v1.supervisor =
          if s1.val < g1.seat_count.val ∧ s1 ≠ c1 ∧ bitAt v1.visible_mask s1.val
          then s1 else types.NO_SEAT := by
        unfold v1 projectViewRaw; simp [hgu1, s1]
      have hv2s : v2.supervisor =
          if s2.val < g2.seat_count.val ∧ s2 ≠ c2 ∧ bitAt v2.visible_mask s2.val
          then s2 else types.NO_SEAT := by
        unfold v2 projectViewRaw; simp [hgu2, s2]
      have hc1_iff : (s1.val < g1.seat_count.val ∧ s1 ≠ c1 ∧ bitAt v1.visible_mask s1.val = true) ↔
          (ActiveAuth g1 c1.val s1.val ∧ s1.val ≠ c1.val) := by
        constructor
        · rintro ⟨_, hne, hv⟩; exact ⟨(hvis1 s1.val).mp hv, fun h => hne (UScalar.eq_of_val_eq h)⟩
        · rintro ⟨ha, hne⟩; exact ⟨ha.1, fun h => hne (UScalar.val_eq_of_eq h), (hvis1 s1.val).mpr ha⟩
      have hc2_iff : (s2.val < g2.seat_count.val ∧ s2 ≠ c2 ∧ bitAt v2.visible_mask s2.val = true) ↔
          (ActiveAuth g2 c2.val s2.val ∧ s2.val ≠ c2.val) := by
        constructor
        · rintro ⟨_, hne, hv⟩; exact ⟨(hvis2 s2.val).mp hv, fun h => hne (UScalar.eq_of_val_eq h)⟩
        · rintro ⟨ha, hne⟩; exact ⟨ha.1, fun h => hne (UScalar.val_eq_of_eq h), (hvis2 s2.val).mpr ha⟩
      by_cases h1 : ActiveAuth g1 c1.val s1.val ∧ s1.val ≠ c1.val
      · have h2a := hss.1 h1
        have h2ne : s2.val ≠ c2.val := fun heq =>
          h1.2 (hphi_inj s1.val c1.val h1.1 hc1_auth (h2a.2.symm.trans (heq.trans hlow.phi_caller.symm)))
        have h2 : ActiveAuth g2 c2.val s2.val ∧ s2.val ≠ c2.val := ⟨h2a.1, h2ne⟩
        have hv1eq : v1.supervisor = s1 := by rw [hv1s, ite_eq_left (hc1_iff.mpr h1)]
        have hv2eq : v2.supervisor = s2 := by rw [hv2s, ite_eq_left (hc2_iff.mpr h2)]
        have hs1ne : s1 ≠ types.NO_SEAT := fun heq => by
          have := UScalar.val_eq_of_eq heq; rw [no_seat_val] at this; have := hlow.active1.2.1; have := h1.1.1; omega
        have hs2ne : s2 ≠ types.NO_SEAT := fun heq => by
          have := UScalar.val_eq_of_eq heq; rw [no_seat_val] at this; have := hlow.active2.2.1; have := h2.1.1; omega
        rw [hv1eq, hv2eq]
        exact ⟨⟨fun h => absurd h hs1ne, fun h => absurd h hs2ne⟩, fun _ => h2a.2⟩
      · have h2 : ¬ (ActiveAuth g2 c2.val s2.val ∧ s2.val ≠ c2.val) := by
          intro h2
          have h1a := hss.2 h2
          have h1ne : s1.val ≠ c1.val := fun heq =>
            h2.2 (by rw [h1a.2, heq, hlow.phi_caller])
          exact h1 ⟨h1a.1, h1ne⟩
        have hv1eq : v1.supervisor = types.NO_SEAT := by rw [hv1s, ite_eq_right (fun h => h1 (hc1_iff.mp h))]
        have hv2eq : v2.supervisor = types.NO_SEAT := by rw [hv2s, ite_eq_right (fun h => h2 (hc2_iff.mp h))]
        rw [hv1eq, hv2eq]
        exact ⟨Iff.rfl, fun hn => absurd rfl hn⟩
    · have hgu2 : bitAt g2.is_guest c2.val = true := by rw [← hlow.same_guest, hgu1]
      have hv1s : v1.supervisor = types.NO_SEAT := by unfold v1 projectViewRaw; simp [hgu1]
      have hv2s : v2.supervisor = types.NO_SEAT := by unfold v2 projectViewRaw; simp [hgu2]
      rw [hv1s, hv2s]
      exact ⟨Iff.rfl, fun hn => absurd rfl hn⟩
  have hgw_rel : (v1.gateway = types.NO_SEAT ↔ v2.gateway = types.NO_SEAT) ∧
      (v1.gateway ≠ types.NO_SEAT → v2.gateway.val = phi v1.gateway.val) := by
    cases hgu1 : bitAt g1.is_guest c1.val
    · have hgu2 : bitAt g2.is_guest c2.val = false := by rw [← hlow.same_guest, hgu1]
      have hv1g : v1.gateway = types.NO_SEAT := by unfold v1 projectViewRaw; simp [hgu1]
      have hv2g : v2.gateway = types.NO_SEAT := by unfold v2 projectViewRaw; simp [hgu2]
      rw [hv1g, hv2g]
      exact ⟨Iff.rfl, fun hn => absurd rfl hn⟩
    · have hgu2 : bitAt g2.is_guest c2.val = true := by rw [← hlow.same_guest, hgu1]
      have hsg := hlow.same_gateway hgu1
      set gw1 := arrGet g1.gateway_target c1.val
      set gw2 := arrGet g2.gateway_target c2.val
      have hv1g : v1.gateway =
          if gw1.val < g1.seat_count.val ∧ gw1 ≠ c1 ∧ bitAt g1.is_gateway gw1.val ∧
             bitAt g1.revoked_mask gw1.val = false ∧ bitAt v1.visible_mask gw1.val
          then gw1 else types.NO_SEAT := by
        unfold v1 projectViewRaw; simp [hgu1, gw1]
      have hv2g : v2.gateway =
          if gw2.val < g2.seat_count.val ∧ gw2 ≠ c2 ∧ bitAt g2.is_gateway gw2.val ∧
             bitAt g2.revoked_mask gw2.val = false ∧ bitAt v2.visible_mask gw2.val
          then gw2 else types.NO_SEAT := by
        unfold v2 projectViewRaw; simp [hgu2, gw2]
      have hc1_iff : (gw1.val < g1.seat_count.val ∧ gw1 ≠ c1 ∧ bitAt g1.is_gateway gw1.val = true ∧
            bitAt g1.revoked_mask gw1.val = false ∧ bitAt v1.visible_mask gw1.val = true) ↔
          (ActiveAuth g1 c1.val gw1.val ∧ gw1.val ≠ c1.val) := by
        constructor
        · rintro ⟨_, hne, _, _, hv⟩; exact ⟨(hvis1 gw1.val).mp hv, fun h => hne (UScalar.eq_of_val_eq h)⟩
        · rintro ⟨ha, hne⟩
          have hdisj := ha.2.2
          simp only [hne, hgu1, ↓reduceIte, false_or] at hdisj
          exact ⟨ha.1, fun h => hne (UScalar.val_eq_of_eq h), hdisj.2.2.1, ha.2.1, (hvis1 gw1.val).mpr ha⟩
      have hc2_iff : (gw2.val < g2.seat_count.val ∧ gw2 ≠ c2 ∧ bitAt g2.is_gateway gw2.val = true ∧
            bitAt g2.revoked_mask gw2.val = false ∧ bitAt v2.visible_mask gw2.val = true) ↔
          (ActiveAuth g2 c2.val gw2.val ∧ gw2.val ≠ c2.val) := by
        constructor
        · rintro ⟨_, hne, _, _, hv⟩; exact ⟨(hvis2 gw2.val).mp hv, fun h => hne (UScalar.eq_of_val_eq h)⟩
        · rintro ⟨ha, hne⟩
          have hdisj := ha.2.2
          simp only [hne, hgu2, ↓reduceIte, false_or] at hdisj
          exact ⟨ha.1, fun h => hne (UScalar.val_eq_of_eq h), hdisj.2.2.1, ha.2.1, (hvis2 gw2.val).mpr ha⟩
      by_cases h1 : ActiveAuth g1 c1.val gw1.val ∧ gw1.val ≠ c1.val
      · have h2a := hsg.1 h1
        have h2ne : gw2.val ≠ c2.val := fun heq =>
          h1.2 (hphi_inj gw1.val c1.val h1.1 hc1_auth (h2a.2.symm.trans (heq.trans hlow.phi_caller.symm)))
        have h2 : ActiveAuth g2 c2.val gw2.val ∧ gw2.val ≠ c2.val := ⟨h2a.1, h2ne⟩
        have hv1eq : v1.gateway = gw1 := by rw [hv1g, ite_eq_left (hc1_iff.mpr h1)]
        have hv2eq : v2.gateway = gw2 := by rw [hv2g, ite_eq_left (hc2_iff.mpr h2)]
        have hgw1ne : gw1 ≠ types.NO_SEAT := fun heq => by
          have := UScalar.val_eq_of_eq heq; rw [no_seat_val] at this; have := hlow.active1.2.1; have := h1.1.1; omega
        have hgw2ne : gw2 ≠ types.NO_SEAT := fun heq => by
          have := UScalar.val_eq_of_eq heq; rw [no_seat_val] at this; have := hlow.active2.2.1; have := h2.1.1; omega
        rw [hv1eq, hv2eq]
        exact ⟨⟨fun h => absurd h hgw1ne, fun h => absurd h hgw2ne⟩, fun _ => h2a.2⟩
      · have h2 : ¬ (ActiveAuth g2 c2.val gw2.val ∧ gw2.val ≠ c2.val) := by
          intro h2
          have h1a := hsg.2 h2
          have h1ne : gw1.val ≠ c1.val := fun heq =>
            h2.2 (by rw [h1a.2, heq, hlow.phi_caller])
          exact h1 ⟨h1a.1, h1ne⟩
        have hv1eq : v1.gateway = types.NO_SEAT := by rw [hv1g, ite_eq_right (fun h => h1 (hc1_iff.mp h))]
        have hv2eq : v2.gateway = types.NO_SEAT := by rw [hv2g, ite_eq_right (fun h => h2 (hc2_iff.mp h))]
        rw [hv1eq, hv2eq]
        exact ⟨Iff.rfl, fun hn => absurd rfl hn⟩
  have hpeer_map : maskBits v2.peer_mask = (maskBits v1.peer_mask).map phi := by
    cases hgu1 : bitAt g1.is_guest c1.val
    · have hgu2 : bitAt g2.is_guest c2.val = false := by rw [← hlow.same_guest, hgu1]
      have hpm1 : ∀ t, bitAt v1.peer_mask t = true ↔
          ActiveAuth g1 c1.val t ∧ t ≠ c1.val ∧ t ≠ v1.supervisor.val := by
        intro t
        have hpeq : v1.peer_mask = (v1.visible_mask &&& ~~~bitOfMask c1.val) &&& ~~~bitOfMask v1.supervisor.val := by
          unfold v1 projectViewRaw; simp [hgu1]
        rw [hpeq]
        simp only [bitAt_and, bitAt_not, bitAt_bitOfMask, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not, hvis1]
        constructor
        · rintro ⟨⟨ha, ht64, hnc⟩, _, hns⟩
          exact ⟨ha, fun h => hnc ⟨ht64, h⟩, fun h => hns ⟨ht64, h⟩⟩
        · rintro ⟨ha, hnc, hns⟩
          have ht64 : t < 64 := by have := hlow.active1.2.1; have := ha.1; omega
          exact ⟨⟨ha, ht64, fun ⟨_, h⟩ => hnc h⟩, ht64, fun ⟨_, h⟩ => hns h⟩
      have hpm2 : ∀ u, bitAt v2.peer_mask u = true ↔
          ActiveAuth g2 c2.val u ∧ u ≠ c2.val ∧ u ≠ v2.supervisor.val := by
        intro u
        have hpeq : v2.peer_mask = (v2.visible_mask &&& ~~~bitOfMask c2.val) &&& ~~~bitOfMask v2.supervisor.val := by
          unfold v2 projectViewRaw; simp [hgu2]
        rw [hpeq]
        simp only [bitAt_and, bitAt_not, bitAt_bitOfMask, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not, hvis2]
        constructor
        · rintro ⟨⟨ha, hu64, hnc⟩, _, hns⟩
          exact ⟨ha, fun h => hnc ⟨hu64, h⟩, fun h => hns ⟨hu64, h⟩⟩
        · rintro ⟨ha, hnc, hns⟩
          have hu64 : u < 64 := by have := hlow.active2.2.1; have := ha.1; omega
          exact ⟨⟨ha, hu64, fun ⟨_, h⟩ => hnc h⟩, hu64, fun ⟨_, h⟩ => hns h⟩
      apply maskBits_map_of_order_iso v1.peer_mask v2.peer_mask phi
      · intro a b _ _ ha hb hlt
        exact hlow.phi_mono a b ((hpm1 a).mp ha).1 ((hpm1 b).mp hb).1 hlt
      · intro t _ ht
        obtain ⟨ha1, hnc1, hns1⟩ := (hpm1 t).mp ht
        have ha2 := hlow.phi_maps_auth t ha1
        have hnc2 : phi t ≠ c2.val := fun heq =>
          hnc1 (hphi_inj t c1.val ha1 hc1_auth (heq.trans hlow.phi_caller.symm))
        have hns2 : phi t ≠ v2.supervisor.val := by
          intro heq
          by_cases hv2no : v2.supervisor = types.NO_SEAT
          · rw [hv2no, no_seat_val] at heq; have := hlow.active2.2.1; have := ha2.1; omega
          · have hv1ne : v1.supervisor ≠ types.NO_SEAT := fun h => hv2no (hsup_rel.1.mp h)
            have hsup1_auth : ActiveAuth g1 c1.val v1.supervisor.val := by
              have hvs : v1.supervisor =
                  if (arrGet g1.supervisors c1.val).val < g1.seat_count.val ∧
                     arrGet g1.supervisors c1.val ≠ c1 ∧
                     bitAt v1.visible_mask (arrGet g1.supervisors c1.val).val
                  then arrGet g1.supervisors c1.val else types.NO_SEAT := by
                unfold v1 projectViewRaw; simp [hgu1]
              by_cases hc : (arrGet g1.supervisors c1.val).val < g1.seat_count.val ∧
                  arrGet g1.supervisors c1.val ≠ c1 ∧
                  bitAt v1.visible_mask (arrGet g1.supervisors c1.val).val = true
              · have hv1eq : v1.supervisor = arrGet g1.supervisors c1.val := by
                  rw [hvs, ite_eq_left hc]
                rw [hv1eq]
                exact (hvis1 _).mp hc.2.2
              · have hv1eq : v1.supervisor = types.NO_SEAT := by
                  rw [hvs, ite_eq_right hc]
                exact absurd hv1eq hv1ne
            have hfeq := hsup_rel.2 hv1ne
            exact hns1 (hphi_inj t v1.supervisor.val ha1 hsup1_auth (heq.trans hfeq))
        exact ⟨by have := hlow.active2.2.1; have := ha2.1; omega, (hpm2 (phi t)).mpr ⟨ha2, hnc2, hns2⟩⟩
      · intro u _ hu
        obtain ⟨ha2, hnc2, hns2⟩ := (hpm2 u).mp hu
        obtain ⟨t, ha1, rfl⟩ := hlow.phi_surj_auth u ha2
        have hnc1 : t ≠ c1.val := fun heq => hnc2 (by rw [heq, hlow.phi_caller])
        have hns1 : t ≠ v1.supervisor.val := by
          intro heq
          by_cases hv1no : v1.supervisor = types.NO_SEAT
          · rw [hv1no, no_seat_val] at heq; have := hlow.active1.2.1; have := ha1.1; omega
          · have hfeq := hsup_rel.2 hv1no
            exact hns2 (by rw [heq, ← hfeq])
        exact ⟨t, by have := hlow.active1.2.1; have := ha1.1; omega, (hpm1 t).mpr ⟨ha1, hnc1, hns1⟩, rfl⟩
    · have hgu2 : bitAt g2.is_guest c2.val = true := by rw [← hlow.same_guest, hgu1]
      have hp1 : v1.peer_mask = 0#u64 := by unfold v1 projectViewRaw; simp [hgu1]
      have hp2 : v2.peer_mask = 0#u64 := by unfold v2 projectViewRaw; simp [hgu2]
      have hm0 : maskBits 0#u64 = [] := by
        unfold maskBits
        simp
      rw [hp1, hp2, hm0]
      rfl
  have hcp1 := collectPeersSpec_props v1.peer_mask
  have hcp2 := collectPeersSpec_props v2.peer_mask
  have hlenEq : popcount64 v1.peer_mask = popcount64 v2.peer_mask := by
    unfold popcount64; rw [hpeer_map, List.length_map]
  have hvc1 : v1.visible_peer_count.val = popcount64 v1.peer_mask := by
    unfold v1 projectViewRaw; exact hcp1.1
  have hvc2 : v2.visible_peer_count.val = popcount64 v2.peer_mask := by
    unfold v2 projectViewRaw; exact hcp2.1
  have hvcEq : v1.visible_peer_count = v2.visible_peer_count :=
    UScalar.eq_of_val_eq (by rw [hvc1, hvc2, hlenEq])
  have hgc1 : v1.guide_peer_count.val = min (popcount64 v1.peer_mask) 6 := by
    unfold v1 projectViewRaw; exact hcp1.2.1
  have hgc2 : v2.guide_peer_count.val = min (popcount64 v2.peer_mask) 6 := by
    unfold v2 projectViewRaw; exact hcp2.2.1
  have hgcEq : v1.guide_peer_count = v2.guide_peer_count :=
    UScalar.eq_of_val_eq (by rw [hgc1, hgc2, hlenEq])
  have htrEq : v1.peers_truncated = v2.peers_truncated := by
    have ht1 : v1.peers_truncated = decide (v1.visible_peer_count > types.MAX_GUIDE_PEERS_U8) := rfl
    have ht2 : v2.peers_truncated = decide (v2.visible_peer_count > types.MAX_GUIDE_PEERS_U8) := rfl
    rw [ht1, ht2, hvcEq]
  have hgpMap : ∀ k, k < v1.guide_peer_count.val →
      (arrGet v2.guide_peers k).val = phi (arrGet v1.guide_peers k).val := by
    intro k hk
    have hk6 : k < 6 := by rw [hgc1] at hk; omega
    have hk2 : k < v2.guide_peer_count.val := by rw [← hgcEq]; exact hk
    have h1k := hcp1.2.2 k hk6
    have h2k := hcp2.2.2 k hk6
    have hgp1 : v1.guide_peers =
        (collectPeersSpec v1.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).1 := rfl
    have hgp2 : v2.guide_peers =
        (collectPeersSpec v2.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).1 := rfl
    have hgc1' : v1.guide_peer_count =
        (collectPeersSpec v1.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.2 := rfl
    have hgc2' : v2.guide_peer_count =
        (collectPeersSpec v2.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).2.2 := rfl
    rw [hgc1'] at hk; rw [hgc2'] at hk2
    simp only [hk, ↓reduceDIte] at h1k
    simp only [hk2, ↓reduceDIte] at h2k
    rw [hgp1, hgp2, h1k, h2k, hpeer_map]
    have hkl : k < (maskBits v1.peer_mask).length := by
      have := hcp1.2.1; unfold popcount64 at this; omega
    have hklm : k < ((maskBits v1.peer_mask).map phi).length := by rw [List.length_map]; exact hkl
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
      List.getElem?_eq_getElem hklm, List.getElem_map]
    rfl
  have hroute_auth : ∀ t1 t2 : Std.U8, ActiveAuth g1 c1.val t1.val → t2.val = phi t1.val →
      (∀ m, routing.check_route g1 c1 t1 = ok (.Ok ⟨c1, t1, m⟩) ↔
        routing.check_route g2 c2 t2 = ok (.Ok ⟨c2, t2, m⟩)) ∧
      (∀ e, routing.check_route g1 c1 t1 = ok (.Err e) ↔
        routing.check_route g2 c2 t2 = ok (.Err e)) := by
    intro t1 t2 ha1 ht2
    have ha2 : ActiveAuth g2 c2.val t2.val := ht2 ▸ hlow.phi_maps_auth t1.val ha1
    rw [check_route_eq, check_route_eq]
    unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
    rw [hcc1, hcc2]
    dsimp only
    have ho1 : bitAt (effectiveObserveRaw g1 c1) t1.val = true := (hvis1 t1.val).mpr ha1
    have ho2 : bitAt (effectiveObserveRaw g2 c2) t2.val = true := (hvis2 t2.val).mpr ha2
    have hlt1 : ¬ (t1.val ≥ g1.seat_count.val) := by have := ha1.1; omega
    have hlt2 : ¬ (t2.val ≥ g2.seat_count.val) := by have := ha2.1; omega
    by_cases hself1 : t1 = c1
    · have hself2 : t2 = c2 := UScalar.eq_of_val_eq (by rw [ht2, hself1, hlow.phi_caller])
      simp [hself1, hself2, liftResult]
    · have hself2 : t2 ≠ c2 := fun heq =>
        hself1 (UScalar.eq_of_val_eq (hphi_inj t1.val c1.val ha1 hc1_auth
          (ht2.symm.trans ((UScalar.val_eq_of_eq heq).trans hlow.phi_caller.symm))))
      have hmsg_eq : bitAt ((effectiveObserveRaw g1 c1 &&& arrGet g1.message_grants c1.val) &&& ~~~bitOfMask c1.val) t1.val =
          bitAt ((effectiveObserveRaw g2 c2 &&& arrGet g2.message_grants c2.val) &&& ~~~bitOfMask c2.val) t2.val := by
        have hm1 : bitAt ((effectiveObserveRaw g1 c1 &&& arrGet g1.message_grants c1.val) &&& ~~~bitOfMask c1.val) t1.val =
            bitAt (arrGet g1.message_grants c1.val) t1.val := by
          have ht1_64 : t1.val < 64 := by have := hlow.active1.2.1; have := ha1.1; omega
          have hne : t1.val ≠ c1.val := fun h => hself1 (UScalar.eq_of_val_eq h)
          simp [bitAt_and, bitAt_not, bitAt_bitOfMask, ho1, ht1_64, hne]
        have hm2 : bitAt ((effectiveObserveRaw g2 c2 &&& arrGet g2.message_grants c2.val) &&& ~~~bitOfMask c2.val) t2.val =
            bitAt (arrGet g2.message_grants c2.val) t2.val := by
          have ht2_64 : t2.val < 64 := by have := hlow.active2.2.1; have := ha2.1; omega
          have hne : t2.val ≠ c2.val := fun h => hself2 (UScalar.eq_of_val_eq h)
          simp [bitAt_and, bitAt_not, bitAt_bitOfMask, ho2, ht2_64, hne]
        rw [hm1, hm2, ht2, hlow.same_message_grants t1.val ha1]
      simp only [hself1, hself2, hlt1, hlt2, ho1, ho2, Bool.true_eq_false, or_self, ↓reduceIte,
        hmsg_eq]
      cases hmv : bitAt ((effectiveObserveRaw g2 c2 &&& arrGet g2.message_grants c2.val) &&& ~~~bitOfMask c2.val) t2.val
      · simp [liftResult]
      · simp only [Bool.true_eq_false, ↓reduceIte, liftResult, id_eq]
        cases hgu1 : bitAt g1.is_guest c1.val
        · have hgu2 : bitAt g2.is_guest c2.val = false := by rw [← hlow.same_guest, hgu1]
          have hss := hlow.same_supervisor hgu1
          have hsup_eq : (t1 = arrGet g1.supervisors c1.val) ↔ (t2 = arrGet g2.supervisors c2.val) := by
            constructor
            · intro h1eq
              have h1ne : (arrGet g1.supervisors c1.val).val ≠ c1.val := fun h =>
                hself1 (UScalar.eq_of_val_eq (by rw [h1eq]; exact h))
              have h1a : ActiveAuth g1 c1.val (arrGet g1.supervisors c1.val).val := h1eq ▸ ha1
              have h2a := hss.1 ⟨h1a, h1ne⟩
              exact UScalar.eq_of_val_eq (by rw [ht2, h1eq, h2a.2])
            · intro h2eq
              have h2ne : (arrGet g2.supervisors c2.val).val ≠ c2.val := fun h =>
                hself2 (UScalar.eq_of_val_eq (by rw [h2eq]; exact h))
              have h2a : ActiveAuth g2 c2.val (arrGet g2.supervisors c2.val).val := h2eq ▸ ha2
              have h1a := hss.2 ⟨h2a, h2ne⟩
              have hphiEq : phi t1.val = phi (arrGet g1.supervisors c1.val).val := by
                rw [← ht2, h2eq, h1a.2]
              exact UScalar.eq_of_val_eq (hphi_inj _ _ ha1 h1a.1 hphiEq)
          simp only [hgu2, Bool.false_eq_true, ↓reduceIte]
          by_cases hs1 : t1 = arrGet g1.supervisors c1.val
          · have hs2 := hsup_eq.mp hs1
            simp [hs1, hs2]
          · have hs2 : ¬ (t2 = arrGet g2.supervisors c2.val) := fun h => hs1 (hsup_eq.mpr h)
            simp [hs1, hs2]
        · have hgu2 : bitAt g2.is_guest c2.val = true := by rw [← hlow.same_guest, hgu1]
          simp [hgu2]
  have hroute_hidden : ∀ t1 t2 : Std.U8, ¬ ActiveAuth g1 c1.val t1.val → ¬ ActiveAuth g2 c2.val t2.val →
      routing.check_route g1 c1 t1 = ok (.Err .AccessDenied) ∧
      routing.check_route g2 c2 t2 = ok (.Err .AccessDenied) := by
    intro t1 t2 hna1 hna2
    have hf1 : bitAt (effectiveObserveRaw g1 c1) t1.val = false :=
      Bool.eq_false_iff.mpr (fun ht => hna1 ((hvis1 t1.val).mp ht))
    have hf2 : bitAt (effectiveObserveRaw g2 c2) t2.val = false :=
      Bool.eq_false_iff.mpr (fun ht => hna2 ((hvis2 t2.val).mp ht))
    rw [check_route_eq, check_route_eq]
    unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
    rw [hcc1, hcc2]
    simp [hf1, hf2, liftResult]
  refine ⟨v1, v2, hpv1, hpv2, hlow.same_guest, hvcEq, htrEq, hgcEq,
    hsup_rel.1, hsup_rel.2, hgw_rel.1, hgw_rel.2,
    hvis_map, hpeer_map, hmsg_map, hgpMap, hroute_auth, hroute_hidden, ?_⟩
  intro hphi hcEq
  subst hphi hcEq
  have hvmEq : v1.visible_mask = v2.visible_mask := by
    apply u64_eq_of_bitAt
    intro i hi
    have h1 := mem_maskBits v1.visible_mask i
    have h2 := mem_maskBits v2.visible_mask i
    rw [hvis_map, List.map_id] at h2
    cases hb1 : bitAt v1.visible_mask i <;> cases hb2 : bitAt v2.visible_mask i
    · rfl
    · have := h1.mp (h2.mpr ⟨hi, hb2⟩); rw [hb1] at this; cases this.2
    · have := h2.mp (h1.mpr ⟨hi, hb1⟩); rw [hb2] at this; cases this.2
    · rfl
  have hpmEq : v1.peer_mask = v2.peer_mask := by
    apply u64_eq_of_bitAt
    intro i hi
    have h1 := mem_maskBits v1.peer_mask i
    have h2 := mem_maskBits v2.peer_mask i
    rw [hpeer_map, List.map_id] at h2
    cases hb1 : bitAt v1.peer_mask i <;> cases hb2 : bitAt v2.peer_mask i
    · rfl
    · have := h1.mp (h2.mpr ⟨hi, hb2⟩); rw [hb1] at this; cases this.2
    · have := h2.mp (h1.mpr ⟨hi, hb1⟩); rw [hb2] at this; cases this.2
    · rfl
  have hmmEq : v1.messageable_mask = v2.messageable_mask := by
    apply u64_eq_of_bitAt
    intro i hi
    have h1 := mem_maskBits v1.messageable_mask i
    have h2 := mem_maskBits v2.messageable_mask i
    rw [hmsg_map, List.map_id] at h2
    cases hb1 : bitAt v1.messageable_mask i <;> cases hb2 : bitAt v2.messageable_mask i
    · rfl
    · have := h1.mp (h2.mpr ⟨hi, hb2⟩); rw [hb1] at this; cases this.2
    · have := h2.mp (h1.mpr ⟨hi, hb1⟩); rw [hb2] at this; cases this.2
    · rfl
  have hsupEq : v1.supervisor = v2.supervisor := by
    by_cases hno : v1.supervisor = types.NO_SEAT
    · rw [hno, hsup_rel.1.mp hno]
    · exact UScalar.eq_of_val_eq (hsup_rel.2 hno).symm
  have hgwEq : v1.gateway = v2.gateway := by
    by_cases hno : v1.gateway = types.NO_SEAT
    · rw [hno, hgw_rel.1.mp hno]
    · exact UScalar.eq_of_val_eq (hgw_rel.2 hno).symm
  have hgpEq : v1.guide_peers = v2.guide_peers := by
    have h1 : v1.guide_peers =
        (collectPeersSpec v1.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).1 := rfl
    have h2 : v2.guide_peers =
        (collectPeersSpec v2.peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0).1 := rfl
    rw [h1, h2, hpmEq]
  have hvEq : v1 = v2 := by
    have hmk : ∀ (a b : types.ProjectedView),
        a.caller = b.caller → a.caller_is_guest = b.caller_is_guest →
        a.supervisor = b.supervisor → a.gateway = b.gateway →
        a.visible_mask = b.visible_mask → a.peer_mask = b.peer_mask →
        a.messageable_mask = b.messageable_mask →
        a.visible_peer_count = b.visible_peer_count →
        a.peers_truncated = b.peers_truncated →
        a.guide_peers = b.guide_peers → a.guide_peer_count = b.guide_peer_count →
        a = b := by
      rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _⟩
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl
    exact hmk v1 v2 rfl hlow.same_guest hsupEq hgwEq hvmEq hpmEq hmmEq hvcEq htrEq hgpEq hgcEq
  refine ⟨by rw [hpv1, hpv2, hvEq], ?_⟩
  intro t
  by_cases ha1 : ActiveAuth g1 c1.val t.val
  · have hr := hroute_auth t t ha1 rfl
    rw [check_route_eq, check_route_eq] at hr ⊢
    cases h1 : checkRouteSpec g1 c1 t with
    | error e =>
      have := hr.2 e
      rw [h1] at this
      have h2 := this.mp rfl
      rw [h2]; rfl
    | ok d =>
      have hd : d = ⟨c1, t, d.mode⟩ := by
        unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec at h1
        rw [hcc1] at h1
        dsimp only at h1
        by_cases h1a : t = c1 ∨ t.val ≥ g1.seat_count.val ∨ bitAt (effectiveObserveRaw g1 c1) t.val = false
        · rw [ite_eq_left h1a] at h1; cases h1
        · rw [ite_eq_right h1a] at h1
          by_cases h1b : bitAt ((effectiveObserveRaw g1 c1 &&& arrGet g1.message_grants c1.val) &&& ~~~bitOfMask c1.val) t.val = false
          · rw [ite_eq_left h1b] at h1; cases h1
          · rw [ite_eq_right h1b] at h1; cases h1; rfl
      have := hr.1 d.mode
      rw [h1, ← hd] at this
      have h2 := this.mp rfl
      rw [h2]; rfl
  · have hna2 : ¬ ActiveAuth g2 c1.val t.val := by
      intro ha2
      obtain ⟨t0, ha0, hEq⟩ := hlow.phi_surj_auth t.val ha2
      simp only [id_eq] at hEq
      exact ha1 (hEq ▸ ha0)
    have hh := hroute_hidden t t ha1 hna2
    rw [hh.1, hh.2]

/-! ## Exported FSPEC-002 Theorems (`CP-SUP-001`..`CP-SUP-004`) -/

/-- `CP-SUP-002`: Biconditional acyclicity of `validate_supervision` and explicit cycle refusal. -/
theorem accepted_graph_acyclic (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize) :
    (supervision.validate_supervision seat_count supervisors = ok (.Ok ()) ↔
      WellFormedAcyclic seat_count.val supervisors) ∧
    (WellFormedSupervision seat_count.val supervisors →
      (∀ i, i < seat_count.val → parentAt supervisors i ≠ i) →
      ¬ WellFormedAcyclic seat_count.val supervisors →
      supervision.validate_supervision seat_count supervisors = ok (.Err .SupervisionCycle)) := by
  constructor
  · rw [validate_supervision_eq]
    constructor
    · intro h
      have hv : validateSupervisionSpec seat_count supervisors = .ok () := by
        cases hvs : validateSupervisionSpec seat_count supervisors with
        | error _ => rw [hvs] at h; simp [liftResult] at h
        | ok u => cases u; rfl
      exact (validateSupervisionSpec_ok_iff seat_count supervisors).mp hv
    · intro hwf
      rw [(validateSupervisionSpec_ok_iff seat_count supervisors).mpr hwf]
      rfl
  · intro hwf hnoself hnotAcyc
    have hsc : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by
      have := hwf.1; have := hwf.2.1; omega
    have hbd0 : checkSupBoundsSpec seat_count.val supervisors 0#u8 0 = 0#u8 :=
      (checkSupBoundsSpec_zero_iff seat_count.val supervisors seat_count.val 0 (by omega)).mpr
        (fun k _ hk => ⟨hwf.2.2 k hk, hnoself k hk⟩)
    have hbv : checkSupBoundsVerdict seat_count supervisors = .ok () := by
      unfold checkSupBoundsVerdict; simp [hsc, hbd0]
    have hnotTerm : ∃ k, 0 ≤ k ∧ k < seat_count.val ∧
        parentPow seat_count.val supervisors seat_count.val k ≠ none := by
      by_contra hall
      apply hnotAcyc
      rw [wellFormedAcyclic_iff_terminates]
      refine ⟨hwf, ?_⟩
      intro i hi
      by_contra hne
      exact hall ⟨i, Nat.zero_le i, hi, hne⟩
    rw [validate_supervision_eq]
    unfold validateSupervisionSpec checkSupAcyclicVerdict
    simp only [hsc, ↓reduceIte, hbv]
    rw [checkSupAcyclicSpec_cycle_err seat_count supervisors hwf hnoself seat_count.val 0 (by omega) hnotTerm]
    rfl

/-- `CP-SUP-001`: Non-self supervision, exact bounds/self refusals, and concrete valid witnesses. -/
theorem no_self_supervision (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize) :
    supervision.validate_supervision seat_count supervisors =
      liftResult id (validateSupervisionSpec seat_count supervisors) ∧
    ((seat_count.val = 0 ∨ seat_count.val > 64) →
      supervision.validate_supervision seat_count supervisors = ok (.Err .SeatCountOutOfBounds)) ∧
    (∀ i, 1 ≤ seat_count.val → seat_count.val ≤ 64 → i < seat_count.val →
      (∀ k, k < i → (parentAt supervisors k = 255 ∨ parentAt supervisors k < seat_count.val) ∧
        parentAt supervisors k ≠ k) →
      (parentAt supervisors i ≠ 255 ∧ parentAt supervisors i ≥ seat_count.val →
        supervision.validate_supervision seat_count supervisors = ok (.Err .InvalidSupervisor)) ∧
      ((parentAt supervisors i = 255 ∨ parentAt supervisors i < seat_count.val) ∧
        parentAt supervisors i = i →
        supervision.validate_supervision seat_count supervisors = ok (.Err .SelfSupervision))) ∧
    (supervision.validate_supervision seat_count supervisors = ok (.Ok ()) →
      1 ≤ seat_count.val ∧ seat_count.val ≤ 64 ∧
      ∀ i, i < seat_count.val →
        (arrGet supervisors i).val ≠ i ∧
        ((arrGet supervisors i).val = 255 ∨ (arrGet supervisors i).val < seat_count.val)) ∧
    supervision.validate_supervision 1#u8 supSingleRoot = ok (.Ok ()) ∧
    supervision.validate_supervision 4#u8 supTwoRootForest = ok (.Ok ()) ∧
    supervision.validate_supervision 64#u8 supChain64 = ok (.Ok ()) := by
  refine ⟨validate_supervision_eq seat_count supervisors, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsc
    rw [validate_supervision_eq, validateSupervisionSpec]
    simp [hsc, liftResult]
  · intro i h1 h64 hi hprev
    have hsc : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by omega
    have hfe := checkSupBoundsSpec_first_err seat_count.val supervisors seat_count.val 0 i
      (by omega) (Nat.zero_le i) hi (fun k _ hki => hprev k hki)
    constructor
    · intro hinv
      rw [validate_supervision_eq, validateSupervisionSpec]
      unfold checkSupBoundsVerdict
      simp [hsc, hfe.1 hinv, liftResult]
    · intro hself
      rw [validate_supervision_eq, validateSupervisionSpec]
      unfold checkSupBoundsVerdict
      simp [hsc, hfe.2 hself, liftResult]
  · intro hok
    have hacyc := (accepted_graph_acyclic seat_count supervisors).1.mp hok
    refine ⟨hacyc.1.1, hacyc.1.2.1, ?_⟩
    intro i hi
    refine ⟨?_, hacyc.1.2.2 i hi⟩
    intro hself
    have h1 : parentPow seat_count.val supervisors 1 i = some i := by
      have h64 := hacyc.1.2.1
      have hself' : parentAt supervisors i = i := hself
      have hnot : ¬ (parentAt supervisors i = 255 ∨ parentAt supervisors i ≥ seat_count.val) := by omega
      rw [parentPow_one_eq_some seat_count.val supervisors i hnot, hself']
    exact hacyc.2 i hi 1 (Nat.le_refl 1) h1
  · exact (accepted_graph_acyclic 1#u8 supSingleRoot).1.mpr supSingleRoot_acyclic
  · exact (accepted_graph_acyclic 4#u8 supTwoRootForest).1.mpr supTwoRootForest_acyclic
  · exact (accepted_graph_acyclic 64#u8 supChain64).1.mpr supChain64_acyclic

/-- `CP-SUP-003`: Full policy validation guarantees authorized escalation for every active non-root seat. -/
theorem nonroot_has_authorized_escalation (g : types.PolicyGraph) (c : Std.U8) :
    supervision.validate_policy g = liftResult id (validatePolicySpec g) ∧
    (supervision.validate_policy g = ok (.Ok ()) →
      WellFormedAcyclic g.seat_count.val g.supervisors ∧
      (g.is_guest &&& g.is_gateway) = 0#u64 ∧
      (∀ k, k < g.seat_count.val →
        (arrGet g.message_grants k &&& ~~~arrGet g.observe_grants k) = 0#u64) ∧
      (∀ k, k < g.seat_count.val → arrGet g.supervisors k ≠ types.NO_SEAT →
        bitAt g.is_guest (arrGet g.supervisors k).val = false) ∧
      (ActiveSeat g c.val →
        (bitAt g.is_guest c.val = true →
          let gw := arrGet g.gateway_target c.val
          ActiveSeat g gw.val ∧ gw ≠ c ∧ bitAt g.is_gateway gw.val = true ∧
          routing.check_route g c gw = ok (.Ok ⟨c, gw, .GatewayOnly⟩)) ∧
        (bitAt g.is_guest c.val = false → arrGet g.supervisors c.val ≠ types.NO_SEAT →
          let p := arrGet g.supervisors c.val
          ActiveSeat g p.val ∧ p ≠ c ∧ bitAt g.is_guest p.val = false ∧
          routing.check_route g c p = ok (.Ok ⟨c, p, .AskSupervisor⟩)))) := by
  refine ⟨validate_policy_eq g, ?_⟩
  intro hpol
  have hp := validate_policy_ok_implies_props g hpol
  refine ⟨hp.acyclic, hp.guest_gw_disjoint, hp.msg_sub_obs, hp.no_guest_sup, ?_⟩
  intro hact
  have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
  constructor
  · intro hgu
    have hgw := hp.active_guest_gw c.val hact.2.2.1 hgu hact.2.2.2
    set gw := arrGet g.gateway_target c.val
    have hgwNe : gw ≠ c := fun h => hgw.2.1 (UScalar.val_eq_of_eq h)
    have hgw64 : gw.val < 64 := by have := hact.2.1; have := hgw.1; omega
    have hobsBit : bitAt (arrGet g.observe_grants c.val) gw.val = true := by
      rw [hgw.2.2.2.2.1, bitAt_bitOfMask]; simp [hgw64]
    have hmsgBit : bitAt (arrGet g.message_grants c.val) gw.val = true := by
      rw [hgw.2.2.2.2.2, bitAt_bitOfMask]; simp [hgw64]
    have hauth : ActiveAuth g c.val gw.val :=
      ⟨hgw.1, hgw.2.2.2.1, Or.inr (by simp [hgu, gw, hgw.2.1, hgw.2.2.1, hobsBit])⟩
    have ho : bitAt (effectiveObserveRaw g c) gw.val = true :=
      (effectiveObserveRaw_bit_iff g c hact gw.val).mpr hauth
    have hm : bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) gw.val = true := by
      simp [bitAt_and, bitAt_not, bitAt_bitOfMask, ho, hmsgBit, hgw64, hgw.2.1]
    refine ⟨⟨hact.1, hact.2.1, hgw.1, hgw.2.2.2.1⟩, hgwNe, hgw.2.2.1, ?_⟩
    rw [check_route_eq]
    unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
    have hnotGe : ¬ (gw.val ≥ g.seat_count.val) := by omega
    simp [hcc, hgwNe, hnotGe, ho, hm, hgu, liftResult]
  · intro hng hsupNe
    have hpa := hp.active_sup_auth c.val hact.2.2.1 hact.2.2.2 hng hsupNe
    set p := arrGet g.supervisors c.val
    have hpNot255 : parentAt g.supervisors c.val ≠ 255 := fun h255 =>
      hsupNe (UScalar.eq_of_val_eq (by rw [no_seat_val]; exact h255))
    have hpLt : p.val < g.seat_count.val := by
      rcases hp.acyclic.1.2.2 c.val hact.2.2.1 with h255 | hltp
      · exact absurd h255 hpNot255
      · exact hltp
    have hpNe : p ≠ c := by
      intro heq
      have h1 : parentPow g.seat_count.val g.supervisors 1 c.val = some c.val := by
        have hnot : ¬ (parentAt g.supervisors c.val = 255 ∨ parentAt g.supervisors c.val ≥ g.seat_count.val) := by
          change ¬ (parentAt g.supervisors c.val = 255 ∨ p.val ≥ g.seat_count.val); omega
        have hval : parentAt g.supervisors c.val = c.val := UScalar.val_eq_of_eq heq
        rw [parentPow_one_eq_some g.seat_count.val g.supervisors c.val hnot, hval]
      exact hp.acyclic.2 c.val hact.2.2.1 1 (Nat.le_refl 1) h1
    have hpNeVal : p.val ≠ c.val := fun h => hpNe (UScalar.eq_of_val_eq h)
    have hp64 : p.val < 64 := by have := hact.2.1; omega
    have hpg : bitAt g.is_guest p.val = false := hp.no_guest_sup c.val hact.2.2.1 hsupNe
    have hauth : ActiveAuth g c.val p.val :=
      ⟨hpLt, hpa.1, Or.inr (by simp [hng, hpa.2.1])⟩
    have ho : bitAt (effectiveObserveRaw g c) p.val = true :=
      (effectiveObserveRaw_bit_iff g c hact p.val).mpr hauth
    have hm : bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) p.val = true := by
      simp [bitAt_and, bitAt_not, bitAt_bitOfMask, ho, hpa.2.2, hp64, hpNeVal]
    refine ⟨⟨hact.1, hact.2.1, hpLt, hpa.1⟩, hpNe, hpg, ?_⟩
    rw [check_route_eq]
    unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
    have hnotGe : ¬ (p.val ≥ g.seat_count.val) := by omega
    simp [hcc, hpNe, hnotGe, ho, hm, hng, p, liftResult]

/-- `CP-SUP-004`: Bounded escalation termination for every active seat of a valid policy graph. -/
theorem escalation_terminates (g : types.PolicyGraph) (c : Std.U8)
    (hpol : supervision.validate_policy g = ok (.Ok ()))
    (hact : ActiveSeat g c.val) :
    ∃ path, supervision.escalation_chain g c = ok (.Ok path) ∧
      (bitAt g.is_guest c.val = false →
        1 ≤ path.len.val ∧ path.len.val ≤ g.seat_count.val ∧
        arrGet path.hops 0 = c ∧
        (∀ k, k + 1 < path.len.val →
          arrGet path.hops (k + 1) = arrGet g.supervisors (arrGet path.hops k).val ∧
          routing.check_route g (arrGet path.hops k) (arrGet path.hops (k + 1)) =
            ok (.Ok ⟨arrGet path.hops k, arrGet path.hops (k + 1), .AskSupervisor⟩)) ∧
        (∀ a b, a < b → b < path.len.val → arrGet path.hops a ≠ arrGet path.hops b) ∧
        arrGet g.supervisors (arrGet path.hops (path.len.val - 1)).val = types.NO_SEAT ∧
        path.terminates_at_root = true ∧ path.terminates_at_gateway = false) ∧
      (bitAt g.is_guest c.val = true →
        path.len = 2#u8 ∧
        arrGet path.hops 0 = c ∧
        arrGet path.hops 1 = arrGet g.gateway_target c.val ∧
        routing.check_route g c (arrGet path.hops 1) =
          ok (.Ok ⟨c, arrGet path.hops 1, .GatewayOnly⟩) ∧
        path.terminates_at_root = false ∧ path.terminates_at_gateway = true) := by
  have hp := validate_policy_ok_implies_props g hpol
  have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
  cases hgu : bitAt g.is_guest c.val
  · have hterm := ((wellFormedAcyclic_iff_terminates g.seat_count.val g.supervisors).mp hp.acyclic).2
      c.val hact.2.2.1
    have hwalk := walkEscSpec_valid g hp g.seat_count.val 0 (Array.repeat 64#usize types.NO_SEAT)
      c 0#u8 (by omega) rfl hact hgu hterm
    rcases hwalk with ⟨hst1, hlo, hhi, _, hpowAll, hedgeAll, hroot⟩
    set res := walkEscSpec g (Array.repeat 64#usize types.NO_SEAT) c 0#u8 0#u8 0
    let path : types.EscalationPath :=
      { hops := res.1, len := res.2.1, terminates_at_root := true, terminates_at_gateway := false }
    have hchain : supervision.escalation_chain g c = ok (.Ok path) := by
      rw [escalation_chain_eq]
      unfold escalationChainSpec
      have hsc : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by have := hact.1; have := hact.2.1; omega
      have hcu : ¬ (c.val ≥ g.seat_count.val) := by have := hact.2.2.1; omega
      have hwd : walkEscVerdict g c = .ok path := by
        unfold walkEscVerdict
        simp only [hsc, hcu, ↓reduceIte]
        change (if res.2.2 = 1#u8 then Except.ok path else _) = Except.ok path
        rw [ite_eq_left hst1]
      simp [hcc, hgu, hwd, liftResult]
    refine ⟨path, hchain, ?_, (fun hf => by cases hf)⟩
    intro _
    have h0u8 : (0#u8).val = 0 := rfl
    have h0 : arrGet path.hops 0 = c := by
      have hp0 := (hpowAll 0 (by rw [h0u8] at hlo ⊢; omega)).1
      simp only [parentPow, Option.some.injEq] at hp0
      exact UScalar.eq_of_val_eq (by simpa [path] using hp0.symm)
    refine ⟨by simpa [path] using hlo, hhi, h0, ?_, ?_, hroot, rfl, rfl⟩
    · intro k hk
      have hk' : k + 1 < res.2.1.val - (0#u8).val := by rw [h0u8]; simpa [path] using hk
      have hed := hedgeAll k hk'
      simp only [h0u8, Nat.zero_add] at hed
      have hcur := hpowAll k (by omega)
      simp only [h0u8, Nat.zero_add] at hcur
      have hneNo : arrGet g.supervisors (arrGet path.hops k).val ≠ types.NO_SEAT := by
        intro hno
        have hnxt := hpowAll (k + 1) hk'
        simp only [h0u8, Nat.zero_add] at hnxt
        have hpowS := hnxt.1
        rw [parentPow, hcur.1] at hpowS
        dsimp only at hpowS
        have h255 : parentAt g.supervisors (arrGet res.1 k).val = 255 := by
          unfold parentAt; change (arrGet g.supervisors (arrGet path.hops k).val).val = 255
          rw [hno, no_seat_val]
        simp [h255] at hpowS
      have hnr := ((nonroot_has_authorized_escalation g (arrGet path.hops k)).2 hpol).2.2.2.2 hcur.2.1
      have hrt := (hnr.2 hcur.2.2 hneNo).2.2.2
      refine ⟨hed, ?_⟩
      simpa [path, hed] using hrt
    · intro a b hab hb heq
      have ha' : a < res.2.1.val - (0#u8).val := by rw [h0u8]; simpa [path] using Nat.lt_trans hab hb
      have hb' : b < res.2.1.val - (0#u8).val := by rw [h0u8]; simpa [path] using hb
      have hpa := hpowAll a ha'
      have hpb := hpowAll b hb'
      simp only [h0u8, Nat.zero_add] at hpa hpb
      have hcyc : parentPow g.seat_count.val g.supervisors (b - a) (arrGet res.1 a).val =
          some (arrGet res.1 a).val := by
        have hadd := parentPow_add g.seat_count.val g.supervisors c.val a (b - a) (arrGet res.1 a).val hpa.1
        rw [Nat.add_sub_of_le (Nat.le_of_lt hab), hpb.1] at hadd
        have hveq : (arrGet res.1 a).val = (arrGet res.1 b).val := UScalar.val_eq_of_eq heq
        rw [← hveq] at hadd
        exact hadd.symm
      exact hp.acyclic.2 (arrGet res.1 a).val hpa.2.1.2.2.1 (b - a) (by omega) hcyc
  · have hgw := hp.active_guest_gw c.val hact.2.2.1 hgu hact.2.2.2
    set gw := arrGet g.gateway_target c.val
    have hgwNe : gw ≠ c := fun h => hgw.2.1 (UScalar.val_eq_of_eq h)
    have hgw64 : gw.val < 64 := by have := hact.2.1; have := hgw.1; omega
    have hobsBit : bitAt (arrGet g.observe_grants c.val) gw.val = true := by
      rw [hgw.2.2.2.2.1, bitAt_bitOfMask]; simp [hgw64]
    have hmsgBit : bitAt (arrGet g.message_grants c.val) gw.val = true := by
      rw [hgw.2.2.2.2.2, bitAt_bitOfMask]; simp [hgw64]
    let hops2 := ((Array.repeat 64#usize types.NO_SEAT).set 0#usize c).set 1#usize gw
    let path : types.EscalationPath :=
      { hops := hops2, len := 2#u8, terminates_at_root := false, terminates_at_gateway := true }
    have hchain : supervision.escalation_chain g c = ok (.Ok path) := by
      rw [escalation_chain_eq]
      unfold escalationChainSpec
      simp [hcc, hgu, gw, hgw.1, hgwNe, hgw.2.2.1, hgw.2.2.2.1, hobsBit, hmsgBit, liftResult, path, hops2]
    have hh0 : arrGet hops2 0 = c := by
      rw [arrGet_set_ne _ 1#usize 0 gw (by simp)]
      simpa using arrGet_set_eq _ 0#usize c (by simp)
    have hh1 : arrGet hops2 1 = gw := by
      simpa using arrGet_set_eq _ 1#usize gw (by simp)
    have hrt := (((nonroot_has_authorized_escalation g c).2 hpol).2.2.2.2 hact).1 hgu
    refine ⟨path, hchain, (fun hf => by cases hf), ?_⟩
    intro _
    exact ⟨rfl, hh0, hh1, by rw [hh1]; exact hrt.2.2.2, rfl, rfl⟩

/-! ## Exported FSPEC-003 Theorems (`CP-RTE-001`..`CP-RTE-006`) -/

/-- `CP-RTE-001`: Directed messaging strictly implies observe authorization and excludes self. -/
theorem message_implies_observe (g : types.PolicyGraph) (c : Std.U8) :
    routing.effective_message_mask g c = liftResult id (effectiveMessageSpec g c) ∧
    ((g.seat_count.val = 0 ∨ g.seat_count.val > 64) →
      routing.effective_message_mask g c = ok (.Err .SeatCountOutOfBounds)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val ≥ g.seat_count.val →
      routing.effective_message_mask g c = ok (.Err .CallerUnknown)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val < g.seat_count.val →
      bitAt g.revoked_mask c.val = true →
      routing.effective_message_mask g c = ok (.Err .Revoked)) ∧
    (∀ obs msg, visibility.effective_observe_mask g c = ok (.Ok obs) →
      routing.effective_message_mask g c = ok (.Ok msg) →
      msg = (obs &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val ∧
      (msg &&& ~~~obs) = 0#u64 ∧
      (∀ t, bitAt msg t = true → bitAt obs t = true) ∧
      bitAt msg c.val = false) := by
  refine ⟨effective_message_mask_eq g c, ?_, ?_, ?_, ?_⟩
  · intro hsc
    rw [effective_message_mask_eq, effectiveMessageSpec, effectiveObserveSpec, checkCallerSpec]
    simp [hsc, liftResult]
  · intro h1 h64 hcu
    rw [effective_message_mask_eq, effectiveMessageSpec, effectiveObserveSpec, checkCallerSpec]
    have hnot : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    simp [hnot, hcu, liftResult]
  · intro h1 h64 hlt hrev
    rw [effective_message_mask_eq, effectiveMessageSpec, effectiveObserveSpec, checkCallerSpec]
    have hnot1 : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hnot2 : ¬ (c.val ≥ g.seat_count.val) := by omega
    simp [hnot1, hnot2, hrev, liftResult]
  · intro obs msg hobs hmsg
    rw [effective_observe_mask_eq] at hobs
    rw [effective_message_mask_eq] at hmsg
    unfold effectiveMessageSpec at hmsg
    cases ho : effectiveObserveSpec g c with
    | error _ => rw [ho] at hobs; simp [liftResult] at hobs
    | ok o =>
      rw [ho] at hobs hmsg
      simp only [liftResult, id_eq, Result.ok.injEq, core.result.Result.Ok.injEq] at hobs hmsg
      subst hobs hmsg
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [u64_and_not_eq_zero_iff]
        intro i _ hi
        simp only [bitAt_and, Bool.and_eq_true] at hi
        exact hi.1.1
      · intro t ht
        simp only [bitAt_and, Bool.and_eq_true] at ht
        exact ht.1.1
      · by_cases hc64 : c.val < 64
        · simp [bitAt_and, bitAt_not, bitAt_bitOfMask, hc64]
        · exact bitAt_ge_64 (by omega)

/-- `CP-RTE-002`: Route adjudication requires explicit observe + message grants with hidden-target indistinguishability. -/
theorem route_requires_grant (g : types.PolicyGraph) (c t : Std.U8) :
    routing.check_route g c t = liftResult id (checkRouteSpec g c t) ∧
    ((g.seat_count.val = 0 ∨ g.seat_count.val > 64) →
      routing.check_route g c t = ok (.Err .SeatCountOutOfBounds)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val ≥ g.seat_count.val →
      routing.check_route g c t = ok (.Err .CallerUnknown)) ∧
    (1 ≤ g.seat_count.val → g.seat_count.val ≤ 64 → c.val < g.seat_count.val →
      bitAt g.revoked_mask c.val = true →
      routing.check_route g c t = ok (.Err .Revoked)) ∧
    (ActiveSeat g c.val →
      let obs := effectiveObserveRaw g c
      let msg := effectiveMessageRaw g c
      ((t = c ∨ t.val ≥ g.seat_count.val ∨ bitAt obs t.val = false) →
        routing.check_route g c t = ok (.Err .AccessDenied)) ∧
      ((t ≠ c ∧ t.val < g.seat_count.val ∧ bitAt obs t.val = true ∧ bitAt msg t.val = false) →
        routing.check_route g c t = ok (.Err .RouteDenied)) ∧
      ((∃ d, routing.check_route g c t = ok (.Ok d)) ↔
        (t ≠ c ∧ t.val < g.seat_count.val ∧ bitAt obs t.val = true ∧ bitAt msg t.val = true)) ∧
      (∀ d, routing.check_route g c t = ok (.Ok d) →
        d.caller = c ∧ d.target = t ∧
        d.mode = (if bitAt g.is_guest c.val then .GatewayOnly
                  else if t = arrGet g.supervisors c.val then .AskSupervisor
                  else .AskPeer))) := by
  refine ⟨check_route_eq g c t, ?_, ?_, ?_, ?_⟩
  · intro hsc
    rw [check_route_eq, checkRouteSpec, effectiveObserveSpec, checkCallerSpec]
    simp [hsc, liftResult]
  · intro h1 h64 hcu
    rw [check_route_eq, checkRouteSpec, effectiveObserveSpec, checkCallerSpec]
    have hnot : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    simp [hnot, hcu, liftResult]
  · intro h1 h64 hlt hrev
    rw [check_route_eq, checkRouteSpec, effectiveObserveSpec, checkCallerSpec]
    have hnot1 : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hnot2 : ¬ (c.val ≥ g.seat_count.val) := by omega
    simp [hnot1, hnot2, hrev, liftResult]
  · intro hact
    have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hbad
      rw [check_route_eq]
      unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
      simp [hcc, hbad, liftResult]
    · rintro ⟨hne, hlt, ho, hm⟩
      rw [check_route_eq]
      unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
      have hnotGe : ¬ (t.val ≥ g.seat_count.val) := by omega
      simp only [hcc, hne, hnotGe, ho, Bool.true_eq_false, or_self, ↓reduceIte]
      change liftResult id (if bitAt (effectiveMessageRaw g c) t.val = false then .error .RouteDenied else _) = _
      simp [hm, liftResult]
    · constructor
      · rintro ⟨d, hd⟩
        rw [check_route_eq] at hd
        unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec at hd
        rw [hcc] at hd
        dsimp only at hd
        by_cases h1 : t = c ∨ t.val ≥ g.seat_count.val ∨ bitAt (effectiveObserveRaw g c) t.val = false
        · rw [ite_eq_left h1] at hd; simp [liftResult] at hd
        · rw [ite_eq_right h1] at hd
          by_cases h2 : bitAt (effectiveMessageRaw g c) t.val = false
          · unfold effectiveMessageRaw at h2
            rw [ite_eq_left h2] at hd; simp [liftResult] at hd
          · have hne : t ≠ c := fun h => h1 (Or.inl h)
            have hlt : t.val < g.seat_count.val := by
              by_contra hge; exact h1 (Or.inr (Or.inl (by omega)))
            have ho : bitAt (effectiveObserveRaw g c) t.val = true :=
              Bool.ne_false_iff.mp (fun hf => h1 (Or.inr (Or.inr hf)))
            have hm : bitAt (effectiveMessageRaw g c) t.val = true :=
              Bool.ne_false_iff.mp h2
            exact ⟨hne, hlt, ho, hm⟩
      · rintro ⟨hne, hlt, ho, hm⟩
        refine ⟨⟨c, t, if bitAt g.is_guest c.val then .GatewayOnly
            else if t = arrGet g.supervisors c.val then .AskSupervisor else .AskPeer⟩, ?_⟩
        rw [check_route_eq]
        unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec
        have hnotGe : ¬ (t.val ≥ g.seat_count.val) := by omega
        simp only [hcc, hne, hnotGe, ho, Bool.true_eq_false, or_self, ↓reduceIte]
        have hm' : bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) t.val = true := hm
        simp [hm', liftResult]
    · intro d hd
      rw [check_route_eq] at hd
      unfold checkRouteSpec effectiveMessageSpec effectiveObserveSpec at hd
      rw [hcc] at hd
      dsimp only at hd
      split at hd
      · simp [liftResult] at hd
      · split at hd
        · simp [liftResult] at hd
        · simp only [liftResult, id_eq, Result.ok.injEq, core.result.Result.Ok.injEq] at hd
          subst hd
          exact ⟨rfl, rfl, rfl⟩

/-- `CP-RTE-003`: Active guests may route strictly to their active authorized gateway (`GatewayOnly`), refusing all others `AccessDenied`. -/
theorem guest_gateway_only (g : types.PolicyGraph) (c t : Std.U8)
    (hact : ActiveSeat g c.val) (hgu : bitAt g.is_guest c.val = true) :
    (∀ d, routing.check_route g c t = ok (.Ok d) →
      t = arrGet g.gateway_target c.val ∧
      t.val < g.seat_count.val ∧ t ≠ c ∧
      bitAt g.is_gateway t.val = true ∧
      bitAt g.revoked_mask t.val = false ∧
      bitAt (arrGet g.observe_grants c.val) t.val = true ∧
      bitAt (arrGet g.message_grants c.val) t.val = true ∧
      d = ⟨c, t, .GatewayOnly⟩) ∧
    (t ≠ arrGet g.gateway_target c.val →
      routing.check_route g c t = ok (.Err .AccessDenied)) ∧
    ((t.val ≥ g.seat_count.val ∨ t = c ∨ bitAt g.is_gateway t.val = false ∨
      bitAt g.revoked_mask t.val = true ∨ bitAt (arrGet g.observe_grants c.val) t.val = false) →
      routing.check_route g c t = ok (.Err .AccessDenied)) := by
  have hrg := (route_requires_grant g c t).2.2.2.2 hact
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hne, hlt, ho, hm⟩ := hrg.2.2.1.mp ⟨d, hd⟩
    obtain ⟨hc, ht, hmode⟩ := hrg.2.2.2 d hd
    have ha := (effectiveObserveRaw_bit_iff g c hact t.val).mp ho
    have hneVal : t.val ≠ c.val := fun h => hne (UScalar.eq_of_val_eq h)
    have hdisj := ha.2.2
    simp only [hneVal, hgu, ↓reduceIte, false_or] at hdisj
    have hteq : t = arrGet g.gateway_target c.val := UScalar.eq_of_val_eq hdisj.1
    have hmsgGrant : bitAt (arrGet g.message_grants c.val) t.val = true := by
      unfold effectiveMessageRaw at hm
      simp only [bitAt_and, Bool.and_eq_true] at hm
      exact hm.1.2
    have hdEq : d = ⟨c, t, .GatewayOnly⟩ := by
      cases d
      simp only [types.RouteDecision.mk.injEq] at hc ht hmode ⊢
      exact ⟨hc, ht, by rw [hmode, hgu]; rfl⟩
    have hgwIs : bitAt g.is_gateway t.val = true := by
      rw [hdisj.1]; exact hdisj.2.2.1
    have hgwObs : bitAt (arrGet g.observe_grants c.val) t.val = true := by
      rw [hdisj.1]; exact hdisj.2.2.2
    exact ⟨hteq, hlt, hne, hgwIs, ha.2.1, hgwObs, hmsgGrant, hdEq⟩
  · intro hneGw
    apply hrg.1
    by_cases hself : t = c
    · exact Or.inl hself
    · right; right
      apply Bool.eq_false_iff.mpr
      intro ho
      have ha := (effectiveObserveRaw_bit_iff g c hact t.val).mp ho
      have hneVal : t.val ≠ c.val := fun h => hself (UScalar.eq_of_val_eq h)
      have hdisj := ha.2.2
      simp only [hneVal, hgu, ↓reduceIte, false_or] at hdisj
      exact hneGw (UScalar.eq_of_val_eq hdisj.1)
  · intro hbad
    apply hrg.1
    by_cases hself : t = c
    · exact Or.inl hself
    · right; right
      apply Bool.eq_false_iff.mpr
      intro ho
      have ha := (effectiveObserveRaw_bit_iff g c hact t.val).mp ho
      have hneVal : t.val ≠ c.val := fun h => hself (UScalar.eq_of_val_eq h)
      have hdisj := ha.2.2
      simp only [hneVal, hgu, ↓reduceIte, false_or] at hdisj
      rcases hbad with hoob | heq | hngw | hrev | hnoobs
      · exact absurd ha.1 (by omega)
      · exact hself heq
      · rw [hdisj.1] at hngw; rw [hngw] at hdisj; cases hdisj.2.2.1
      · have hrevF := ha.2.1; rw [hrev] at hrevF; cases hrevF
      · rw [hdisj.1] at hnoobs; rw [hnoobs] at hdisj; cases hdisj.2.2.2

/-- `CP-RTE-004`: Strict safe label validation biconditional and control/path/non-ASCII exclusion. -/
theorem projected_label_safe (label : types.LabelBuf) :
    (render.validate_label label = ok (.Ok ()) ↔ LabelValid label) ∧
    (¬ LabelValid label → render.validate_label label = ok (.Err .LabelInvalid)) ∧
    (render.validate_label label = ok (.Ok ()) →
      ∀ i, i < label.len.val →
        let b := (arrGet label.bytes i).val
        32 ≤ b ∧ b ≤ 126 ∧ b ≠ 32 ∧ b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 127 ∧ b < 128) := by
  have hiff : render.validate_label label = ok (.Ok ()) ↔ LabelValid label := by
    rw [validate_label_eq]
    unfold validateLabelSpec
    cases hb : validateLabelBool label
    · simp only [Bool.false_eq_true, ↓reduceIte, liftResult, Result.ok.injEq]
      constructor
      · intro h; cases h
      · intro hv
        have := (validateLabelBool_iff_valid label).mpr hv
        rw [hb] at this; cases this
    · simp only [↓reduceIte, liftResult, id_eq, true_iff]
      exact (validateLabelBool_iff_valid label).mp hb
  refine ⟨hiff, ?_, ?_⟩
  · intro hnv
    rw [validate_label_eq]
    unfold validateLabelSpec
    have hf : validateLabelBool label = false :=
      Bool.eq_false_iff.mpr (fun ht => hnv ((validateLabelBool_iff_valid label).mp ht))
    simp [hf, liftResult]
  · intro hok i hi
    have hv := hiff.mp hok
    exact isLabelByte_safe _ (hv.2.2.2.1 i hi)

/-- `CP-RTE-005`: Bounded safe fixed-template guide rendering (`<= 590 <= 1024` bytes, `<= 6` peers). -/
theorem projection_bounded (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize) :
    render.render_guide_block view callerLabel escalationLabel peerLabels =
      liftResult id (renderGuideBlockSpec view callerLabel escalationLabel peerLabels) ∧
    (view.guide_peer_count.val > 6 →
      render.render_guide_block view callerLabel escalationLabel peerLabels =
        ok (.Err .RenderBudgetExceeded)) ∧
    (view.caller_is_guest = true → (view.guide_peer_count ≠ 0#u8 ∨ view.peers_truncated = true) →
      render.render_guide_block view callerLabel escalationLabel peerLabels =
        ok (.Err .RenderBudgetExceeded)) ∧
    (∀ hasEsc, validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc →
      ∃ out, render.render_guide_block view callerLabel escalationLabel peerLabels = ok (.Ok out) ∧
        out.len.val ≤ 590 ∧ out.len.val ≤ 1024 ∧
        out.peer_count = view.guide_peer_count ∧ out.peer_count.val ≤ 6 ∧
        out.buf.val.take out.len.val = guideTemplateBytes view callerLabel escalationLabel peerLabels ∧
        (view.caller_is_guest = true → out.len.val ≤ 176 ∧ out.peer_count = 0#u8) ∧
        (∀ b ∈ out.buf.val.take out.len.val, (32 ≤ b.val ∧ b.val ≤ 126) ∨ b.val = 10)) := by
  refine ⟨render_guide_block_eq view callerLabel escalationLabel peerLabels, ?_, ?_, ?_⟩
  · intro hgt
    rw [render_guide_block_eq]
    unfold renderGuideBlockSpec validateRenderInputsSpec
    simp [hgt, liftResult]
  · intro hgu hor
    rw [render_guide_block_eq]
    unfold renderGuideBlockSpec validateRenderInputsSpec
    by_cases hgt : view.guide_peer_count.val > 6
    · simp [hgt, liftResult]
    · have hcond : (view.caller_is_guest && (view.guide_peer_count != 0#u8 || view.peers_truncated)) = true := by
        rcases hor with hne | htr
        · simp [hgu, bne_iff_ne.mpr hne]
        · simp [hgu, htr]
      simp [hgt, hcond, liftResult]
  · intro hasEsc hvalid
    obtain ⟨out, hout, hm, h590, h6, hguest⟩ :=
      renderGuideBlockSpec_ok_props view callerLabel escalationLabel peerLabels hvalid
    refine ⟨out, ?_, h590, by omega, hm.2.2.1, h6, ?_, hguest, ?_⟩
    · rw [render_guide_block_eq, hout]; rfl
    · rw [hm.1]; exact hm.2.2.2
    · rw [hm.1, hm.2.2.2]
      exact guideTemplateBytes_safe view callerLabel escalationLabel peerLabels hvalid

/-- `CP-RTE-006`: Local-view routing (`check_local_route`) refines full-graph routing (`check_route`). -/
theorem local_route_refines_full_route (g : types.PolicyGraph) (c t : Std.U8)
    (v : types.ProjectedView)
    (hact : ActiveSeat g c.val)
    (hview : visibility.project_view g c = ok (.Ok v)) :
    let localRes := routing.check_local_route v.caller_is_guest (t == c)
      (t == v.gateway && (v.gateway != types.NO_SEAT))
      (t == v.supervisor && (v.supervisor != types.NO_SEAT))
      (bitAt v.visible_mask t.val) (bitAt v.messageable_mask t.val)
    (supervision.validate_policy g = ok (.Ok ()) →
      (∀ m, localRes = ok (.Ok m) ↔ routing.check_route g c t = ok (.Ok ⟨c, t, m⟩)) ∧
      (∀ e, localRes = ok (.Err e) ↔ routing.check_route g c t = ok (.Err e))) ∧
    ((bitAt g.is_guest c.val = false ∨ t ≠ v.gateway ∨ bitAt v.messageable_mask t.val = true) →
      (∀ m, localRes = ok (.Ok m) ↔ routing.check_route g c t = ok (.Ok ⟨c, t, m⟩)) ∧
      (∀ e, localRes = ok (.Err e) ↔ routing.check_route g c t = ok (.Err e))) := by
  have hcc : checkCallerSpec g c = .ok () := (checkCallerSpec_ok_iff g c).mpr hact
  have hvEq : v = projectViewRaw g c := by
    rw [project_view_eq] at hview
    unfold projectViewSpec at hview
    simp only [hcc, liftResult, id_eq, Result.ok.injEq, core.result.Result.Ok.injEq] at hview
    exact hview.symm
  subst hvEq
  have hcore :
      (bitAt g.is_guest c.val = false ∨ t ≠ (projectViewRaw g c).gateway ∨
        bitAt (projectViewRaw g c).messageable_mask t.val = true) →
      (∀ m, routing.check_local_route (projectViewRaw g c).caller_is_guest (t == c)
          (t == (projectViewRaw g c).gateway && ((projectViewRaw g c).gateway != types.NO_SEAT))
          (t == (projectViewRaw g c).supervisor && ((projectViewRaw g c).supervisor != types.NO_SEAT))
          (bitAt (projectViewRaw g c).visible_mask t.val)
          (bitAt (projectViewRaw g c).messageable_mask t.val) = ok (.Ok m) ↔
        routing.check_route g c t = ok (.Ok ⟨c, t, m⟩)) ∧
      (∀ e, routing.check_local_route (projectViewRaw g c).caller_is_guest (t == c)
          (t == (projectViewRaw g c).gateway && ((projectViewRaw g c).gateway != types.NO_SEAT))
          (t == (projectViewRaw g c).supervisor && ((projectViewRaw g c).supervisor != types.NO_SEAT))
          (bitAt (projectViewRaw g c).visible_mask t.val)
          (bitAt (projectViewRaw g c).messageable_mask t.val) = ok (.Err e) ↔
        routing.check_route g c t = ok (.Err e)) := by
    intro hcond
    rw [check_local_route_eq, check_route_eq]
    unfold checkLocalRouteSpec checkRouteSpec effectiveMessageSpec effectiveObserveSpec
    rw [hcc]
    dsimp only
    by_cases hself : t = c
    · simp [hself, liftResult]
    · have hselfF : (t == c) = false := by simp [hself]
      have hoob_obs : t.val ≥ g.seat_count.val → bitAt (effectiveObserveRaw g c) t.val = false := by
        intro hge
        apply Bool.eq_false_iff.mpr
        intro ho
        have ha := (effectiveObserveRaw_bit_iff g c hact t.val).mp ho
        exact absurd ha.1 (by omega)
      cases hgu : bitAt g.is_guest c.val
      · have hcg : (projectViewRaw g c).caller_is_guest = false := hgu
        have hvm : (projectViewRaw g c).visible_mask = effectiveObserveRaw g c := rfl
        have hmm : (projectViewRaw g c).messageable_mask = effectiveMessageRaw g c := rfl
        simp only [hcg, hselfF, hself, hvm, hmm, Bool.false_eq_true, false_or, ↓reduceIte]
        cases ho : bitAt (effectiveObserveRaw g c) t.val
        · simp [liftResult]
        · have htlt : ¬ (t.val ≥ g.seat_count.val) := fun hge => by
            have := hoob_obs hge; rw [ho] at this; cases this
          simp only [htlt, Bool.true_eq_false, or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hm : bitAt (effectiveMessageRaw g c) t.val
          · have hm' : bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) t.val = false := hm
            simp [hm', liftResult]
          · have hm' : bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) t.val = true := hm
            have hsupIff : (t == (projectViewRaw g c).supervisor &&
                ((projectViewRaw g c).supervisor != types.NO_SEAT)) = true ↔
                t = arrGet g.supervisors c.val := by
              unfold projectViewRaw
              simp only [hgu, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
              set p := arrGet g.supervisors c.val
              by_cases hp : p.val < g.seat_count.val ∧ p ≠ c ∧ bitAt (effectiveObserveRaw g c) p.val = true
              · rw [ite_eq_left hp]
                have hpNo : p ≠ types.NO_SEAT := fun h => by
                  have := UScalar.val_eq_of_eq h; rw [no_seat_val] at this; have := hp.1; have := hact.2.1; omega
                simp [hpNo]
              · rw [ite_eq_right hp]
                simp only [ne_eq, not_true_eq_false, and_false, false_iff]
                intro hteq
                apply hp
                rw [← hteq]
                exact ⟨by omega, hself, ho⟩
            simp only [hm', Bool.true_eq_false, ↓reduceIte]
            by_cases hts : t = arrGet g.supervisors c.val
            · rw [hsupIff.mpr hts]
              simp [hts, liftResult]
            · have hf : (t == (projectViewRaw g c).supervisor &&
                  ((projectViewRaw g c).supervisor != types.NO_SEAT)) = false :=
                Bool.eq_false_iff.mpr (fun ht => hts (hsupIff.mp ht))
              simp [hf, hts, liftResult]
      · have hcg : (projectViewRaw g c).caller_is_guest = true := hgu
        have hvm : (projectViewRaw g c).visible_mask = effectiveObserveRaw g c := rfl
        have hmm : (projectViewRaw g c).messageable_mask = effectiveMessageRaw g c := rfl
        simp only [hcg, hselfF, hself, hvm, hmm, Bool.false_eq_true, false_or, ↓reduceIte]
        cases ho : bitAt (effectiveObserveRaw g c) t.val
        · simp [liftResult]
        · have htlt : ¬ (t.val ≥ g.seat_count.val) := fun hge => by
            have := hoob_obs hge; rw [ho] at this; cases this
          have ha := (effectiveObserveRaw_bit_iff g c hact t.val).mp ho
          have hneVal : t.val ≠ c.val := fun h => hself (UScalar.eq_of_val_eq h)
          have hdisj := ha.2.2
          simp only [hneVal, hgu, ↓reduceIte, false_or] at hdisj
          have hteqGw : t = arrGet g.gateway_target c.val := UScalar.eq_of_val_eq hdisj.1
          have hgwIs : bitAt g.is_gateway t.val = true := by
            rw [hdisj.1]; exact hdisj.2.2.1
          have hgwMatch : (projectViewRaw g c).gateway = t := by
            unfold projectViewRaw
            simp only [hgu, ↓reduceIte]
            rw [← hteqGw]
            simp [ha.1, hself, hgwIs, ha.2.1, ho]
          have htNotNo : t ≠ types.NO_SEAT := fun h => by
            have := UScalar.val_eq_of_eq h; rw [no_seat_val] at this; have := hact.2.1; have := ha.1; omega
          have hmTrue : bitAt (effectiveMessageRaw g c) t.val = true := by
            rcases hcond with hng | hneq | hm
            · rw [hgu] at hng; cases hng
            · exact absurd hgwMatch.symm hneq
            · exact hm
          have hm' : bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) t.val = true := hmTrue
          simp [hgwMatch, bne_iff_ne.mpr htNotNo, hmTrue, hm', htlt, liftResult]
  refine ⟨?_, hcore⟩
  intro hpol
  apply hcore
  cases hgu : bitAt g.is_guest c.val
  · exact Or.inl rfl
  · by_cases htgw : t = (projectViewRaw g c).gateway
    · right; right
      have hp := validate_policy_ok_implies_props g hpol
      have hgw := hp.active_guest_gw c.val hact.2.2.1 hgu hact.2.2.2
      have hgwNe : arrGet g.gateway_target c.val ≠ c := fun h => hgw.2.1 (UScalar.val_eq_of_eq h)
      have hgw64 : (arrGet g.gateway_target c.val).val < 64 := by have := hact.2.1; have := hgw.1; omega
      have hobsBit : bitAt (arrGet g.observe_grants c.val) (arrGet g.gateway_target c.val).val = true := by
        rw [hgw.2.2.2.2.1, bitAt_bitOfMask]; simp [hgw64]
      have hmsgBit : bitAt (arrGet g.message_grants c.val) (arrGet g.gateway_target c.val).val = true := by
        rw [hgw.2.2.2.2.2, bitAt_bitOfMask]; simp [hgw64]
      have hauth : ActiveAuth g c.val (arrGet g.gateway_target c.val).val :=
        ⟨hgw.1, hgw.2.2.2.1, Or.inr (by simp [hgu, hgw.2.1, hgw.2.2.1, hobsBit])⟩
      have ho : bitAt (effectiveObserveRaw g c) (arrGet g.gateway_target c.val).val = true :=
        (effectiveObserveRaw_bit_iff g c hact _).mpr hauth
      have hvgw : (projectViewRaw g c).gateway = arrGet g.gateway_target c.val := by
        unfold projectViewRaw
        simp [hgu, hgw.1, hgwNe, hgw.2.2.1, hgw.2.2.2.1, ho]
      rw [htgw, hvgw]
      change bitAt ((effectiveObserveRaw g c &&& arrGet g.message_grants c.val) &&& ~~~bitOfMask c.val) _ = true
      simp [bitAt_and, bitAt_not, bitAt_bitOfMask, ho, hmsgBit, hgw64, hgw.2.1]
    · exact Or.inr (Or.inl htgw)

/-- `CP-SUP-005`: Operational model equality, biconditional total landlord accountability,
precedence-aware exact error refusals (`PolicyCorrupt`, `LandlordUnknown`, `LandlordMissing`),
and concrete positive acceptance witnesses (`landlord.validate_landlords`). -/
theorem landlord_total_accountability (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    landlord.validate_landlords g lc dl = liftResult id (validateLandlordsSpec g lc dl) ∧
    (landlord.validate_landlords g lc dl = ok (.Ok ()) ↔ LandlordsValid g lc dl) ∧
    (supervision.validate_policy g = ok (.Ok ()) → lc.val > 64 →
      landlord.validate_landlords g lc dl = ok (.Err .PolicyCorrupt)) ∧
    (supervision.validate_policy g = ok (.Ok ()) → lc.val ≤ 64 →
      ∀ target : Nat, target < g.seat_count.val →
        (∀ k, k < target → arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc.val) →
        arrGet dl target ≠ types.NO_LANDLORD → (arrGet dl target).val ≥ lc.val →
        landlord.validate_landlords g lc dl = ok (.Err .LandlordUnknown)) ∧
    (supervision.validate_policy g = ok (.Ok ()) → lc.val ≤ 64 →
      (∀ k, k < g.seat_count.val →
        arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc.val) →
      ∀ target : Nat, g.seat_count.val ≤ target → target < 64 →
        (∀ k, g.seat_count.val ≤ k → k < target → arrGet dl k = types.NO_LANDLORD) →
        arrGet dl target ≠ types.NO_LANDLORD →
        landlord.validate_landlords g lc dl = ok (.Err .PolicyCorrupt)) ∧
    (supervision.validate_policy g = ok (.Ok ()) → lc.val ≤ 64 →
      (∀ k, k < g.seat_count.val →
        arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc.val) →
      (∀ k, g.seat_count.val ≤ k → k < 64 → arrGet dl k = types.NO_LANDLORD) →
      ∀ target : Std.U8, ActiveSeat g target.val →
        (∀ k : Std.U8, k.val < target.val → ActiveSeat g k.val →
          ∃ r, landlord.resolve_effective_landlord g lc dl k = ok (.Ok r)) →
        landlord.resolve_effective_landlord g lc dl target = ok (.Err .LandlordMissing) →
        landlord.validate_landlords g lc dl = ok (.Err .LandlordMissing)) ∧
    (supervision.validate_policy g = ok (.Ok ()) → lc.val ≤ 64 →
      (∀ k, k < g.seat_count.val →
        arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc.val) →
      (∀ k, g.seat_count.val ≤ k → k < 64 → arrGet dl k = types.NO_LANDLORD) →
      ∀ s : Std.U8, ActiveSeat g s.val → bitAt g.is_guest s.val = true →
        arrGet dl s.val = types.NO_LANDLORD →
        (∀ k : Std.U8, k.val < s.val → ActiveSeat g k.val →
          ∃ r, landlord.resolve_effective_landlord g lc dl k = ok (.Ok r)) →
        landlord.validate_landlords g lc dl = ok (.Err .LandlordMissing)) ∧
    (∀ s : Std.U8, ActiveSeat g s.val → bitAt g.is_guest s.val = true →
      arrGet dl s.val = types.NO_LANDLORD →
      landlord.validate_landlords g lc dl ≠ ok (.Ok ())) ∧
    landlord.validate_landlords witnessSingleRootGraph 1#u8 witnessSingleRootDL = ok (.Ok ()) ∧
    landlord.validate_landlords witnessInheritGraph 1#u8 witnessSingleRootDL = ok (.Ok ()) ∧
    landlord.resolve_effective_landlord witnessInheritGraph 1#u8 witnessSingleRootDL 1#u8 =
      ok (.Ok { landlord := 0#u8, source_seat := 0#u8, inherited := true }) ∧
    landlord.validate_landlords witnessGuestGraph 2#u8 witnessGuestDL = ok (.Ok ()) :=
  PulseCore.LandlordProofs.landlord_total_accountability g lc dl

/-- `CP-SUP-006`: Hierarchical landlord inheritance, guest isolation, and relevant-set
result-mapping equivariance (`landlord.resolve_effective_landlord`). -/
theorem landlord_inheritance_and_noninterference (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (s : Std.U8)
    (hpol : supervision.validate_policy g = ok (.Ok ()))
    (hlc : lc.val ≤ 64)
    (hact : ActiveSeat g s.val) :
    landlord.resolve_effective_landlord g lc dl s =
      liftResult id (resolveWithFuel g lc dl s g.seat_count.val s) ∧
    (∀ fuel, g.seat_count.val ≤ fuel →
      resolveWithFuel g lc dl s fuel s = resolveWithFuel g lc dl s g.seat_count.val s) ∧
    (arrGet dl s.val ≠ types.NO_LANDLORD →
      if arrGet dl s.val < lc then
        landlord.resolve_effective_landlord g lc dl s =
          ok (.Ok { landlord := arrGet dl s.val, source_seat := s, inherited := false })
      else
        landlord.resolve_effective_landlord g lc dl s = ok (.Err .LandlordUnknown)) ∧
    (bitAt g.is_guest s.val = true → arrGet dl s.val = types.NO_LANDLORD →
      landlord.resolve_effective_landlord g lc dl s = ok (.Err .LandlordMissing)) ∧
    (bitAt g.is_guest s.val = false → arrGet dl s.val = types.NO_LANDLORD →
      arrGet g.supervisors s.val = types.NO_SEAT →
      landlord.resolve_effective_landlord g lc dl s = ok (.Err .LandlordMissing)) ∧
    (bitAt g.is_guest s.val = false → arrGet dl s.val = types.NO_LANDLORD →
      arrGet g.supervisors s.val ≠ types.NO_SEAT →
      let sup := arrGet g.supervisors s.val
      (∀ r, landlord.resolve_effective_landlord g lc dl sup = ok (.Ok r) →
        landlord.resolve_effective_landlord g lc dl s =
          ok (.Ok { landlord := r.landlord, source_seat := r.source_seat, inherited := true })) ∧
      (∀ e, landlord.resolve_effective_landlord g lc dl sup = ok (.Err e) →
        landlord.resolve_effective_landlord g lc dl s = ok (.Err e))) ∧
    (∀ (g2 : types.PolicyGraph) (lc2 : Std.U8) (dl2 : Array Std.U8 64#usize) (φ σ : Std.U8 → Std.U8),
      LandlordChainEquiv g g2 lc lc2 dl dl2 s φ σ →
      landlord.resolve_effective_landlord g2 lc2 dl2 (φ s) =
        mapResolutionResult φ σ (landlord.resolve_effective_landlord g lc dl s)) :=
  PulseCore.LandlordProofs.landlord_inheritance_and_noninterference g lc dl s hpol hlc hact

/-- `CP-RTE-007`: Total biconditional safe contact ASCII validation (`render.validate_contact_ascii`). -/
theorem contact_ascii_safe (contact : types.ContactBuf) :
    (render.validate_contact_ascii contact = ok (.Ok ()) ↔ ContactValid contact) ∧
    (¬ ContactValid contact → render.validate_contact_ascii contact = ok (.Err .ContactInvalid)) ∧
    (render.validate_contact_ascii contact = ok (.Ok ()) →
      ∀ i, i < contact.len.val →
        let b := (arrGet contact.bytes i).val
        32 ≤ b ∧ b ≤ 126 ∧ b ≠ 40 ∧ b ≠ 41 ∧ b ≠ 39 ∧ b ≠ 34 ∧
          b ≠ 96 ∧ b ≠ 44 ∧ b ≠ 92 ∧ b < 128) :=
  PulseCore.LandlordProofs.contact_ascii_safe contact

/-- `CP-RTE-008`: Exact bounded fixed-template guide rendering with `Landlord` line
(`render.render_guide_block_with_landlord`). -/
theorem projection_with_landlord_bounded (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (landlordId : types.LabelBuf) (primaryContact : types.ContactBuf) :
    render.render_guide_block_with_landlord view callerLabel escalationLabel peerLabels
        landlordId primaryContact =
      liftResult id
        (renderGuideWithLandlordSpec view callerLabel escalationLabel peerLabels
          landlordId primaryContact) ∧
    (∀ e, validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .error e →
      render.render_guide_block_with_landlord view callerLabel escalationLabel peerLabels
        landlordId primaryContact = ok (.Err e)) ∧
    (∀ hasEsc, validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc →
      ¬ LabelValid landlordId →
      render.render_guide_block_with_landlord view callerLabel escalationLabel peerLabels
        landlordId primaryContact = ok (.Err .LabelInvalid)) ∧
    (∀ hasEsc, validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc →
      LabelValid landlordId → ¬ ContactValid primaryContact →
      render.render_guide_block_with_landlord view callerLabel escalationLabel peerLabels
        landlordId primaryContact = ok (.Err .ContactInvalid)) ∧
    (∀ hasEsc, validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc →
      LabelValid landlordId → ContactValid primaryContact →
      ∃ out, render.render_guide_block_with_landlord view callerLabel escalationLabel peerLabels
          landlordId primaryContact = ok (.Ok out) ∧
        out.len.val ≤ 798 ∧ out.len.val ≤ 1024 ∧
        out.peer_count = view.guide_peer_count ∧ out.peer_count.val ≤ 6 ∧
        out.buf.val.take out.len.val =
          guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
            landlordId primaryContact ∧
        (view.caller_is_guest = true → out.len.val ≤ 384 ∧ out.peer_count = 0#u8) ∧
        (∀ b ∈ out.buf.val.take out.len.val, (32 ≤ b.val ∧ b.val ≤ 126) ∨ b.val = 10)) :=
  PulseCore.LandlordProofs.projection_with_landlord_bounded view callerLabel escalationLabel
    peerLabels landlordId primaryContact

end PulseCore.Proofs
