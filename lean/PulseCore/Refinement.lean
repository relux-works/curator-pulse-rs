import PulseCore.SpecModel

open Aeneas Aeneas.Std Result ControlFlow pulse_core PulseCore

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace PulseCore.Refinement

/-! ## Monad, Try, Loop, Arithmetic, Cast & Array Helpers -/

abbrev Rust (α : Type) := Result (core.result.Result α types.CoreError)

def liftResult {α β : Type} (f : α → β) : Verdict α → Rust β
  | .ok x => ok (.Ok (f x))
  | .error e => ok (.Err e)

theorem lift_eq_ok {α : Type u} (x : α) : lift x = ok x := rfl

theorem try_branch_ok {α β : Type} (a : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := β) (core.result.Result.Ok a) =
      ok (core.ops.control_flow.ControlFlow.Continue a) := rfl

theorem try_branch_err {α β : Type} (e : β) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (core.result.Result.Err e) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

theorem from_residual_err {α β : Type} (e : β) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame β) (core.result.Result.Err e) =
      ok (core.result.Result.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

attribute [local simp] lift_eq_ok try_branch_ok try_branch_err from_residual_err

/-- Total loop refinement principle using `Nat.strongRecOn` + `rw [loop]`. -/
theorem loop_eq_of_measure {α β : Type}
    (body : α → Result (ControlFlow α β))
    (inv : α → Prop)
    (measure : α → Nat)
    (spec : α → β)
    (hstep : ∀ x, inv x →
      (∃ x', body x = ok (ControlFlow.cont x') ∧ inv x' ∧ measure x' < measure x ∧
        spec x' = spec x) ∨
      body x = ok (ControlFlow.done (spec x))) :
    ∀ x, inv x → loop body x = ok (spec x) := by
  intro x hx
  suffices h : ∀ n x, measure x = n → inv x → loop body x = ok (spec x) from
    h (measure x) x rfl hx
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih x hmx hix
  unfold loop
  rcases hstep x hix with ⟨x', hbody, hix', hlt, hspec⟩ | hdone
  · rw [hbody, bind_ok]
    dsimp only
    rw [← hspec]
    exact ih (measure x') (hmx ▸ hlt) x' rfl hix'
  · rw [hdone, bind_ok]

theorem uadd_eq_ok {ty : UScalarTy} (x y : UScalar ty) (hb : x.val + y.val < 2 ^ ty.numBits) :
    x + y = ok (pack (x.val + y.val)) := by
  have he := UScalar.add_equiv x y
  split at he
  · rename_i z hz
    have hok : x + y = ok z := Result.match.isOk.mp hz
    rw [hok]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [he.2.1, pack_val hb]
  · exact absurd hb he
  · exact he.elim

theorem usub_eq_ok {ty : UScalarTy} (x y : UScalar ty) (hb : y.val ≤ x.val) :
    x - y = ok (pack (x.val - y.val)) := by
  have he := UScalar.sub_equiv x y
  split at he
  · rename_i z hz
    have hok : x - y = ok z := Result.match.isOk.mp hz
    have hzv := he.2.1
    rw [hok]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [pack_val (Nat.lt_of_le_of_lt (Nat.sub_le x.val y.val) x.hBounds)]
    omega
  · omega
  · exact he.elim

private theorem zero_usize_val : (0#usize).val = 0 := by simp

theorem u8_add_one_eq (x : Std.U8) (h : x.val + 1 < 256) :
    x + 1#u8 = ok (pack (x.val + 1)) := by
  simpa using uadd_eq_ok x 1#u8 (by simp [UScalarTy.U8_numBits_eq]; exact h)

theorem u16_add_one_eq (x : Std.U16) (h : x.val + 1 < 65536) :
    x + 1#u16 = ok (pack (x.val + 1)) := by
  simpa using uadd_eq_ok x 1#u16 (by simp [UScalarTy.U16_numBits_eq]; exact h)

theorem usize_add_eq (x y : Std.Usize) (h : x.val + y.val < 2 ^ 32) :
    x + y = ok (pack (x.val + y.val)) :=
  uadd_eq_ok x y (lt_two_pow_usize h)

theorem usize_add_one_eq (x : Std.Usize) (h : x.val + 1 < 2 ^ 32) :
    x + 1#usize = ok (pack (x.val + 1)) := by
  simpa using uadd_eq_ok x 1#usize (by simp; exact lt_two_pow_usize h)

theorem cast_usize_u8_eq_pack (x : Std.Usize) (h : x.val < 256) :
    UScalar.cast .U8 x = pack x.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U8 x (by simp only [UScalarTy.U8_numBits_eq]; omega)]
  rw [pack_u8_val h]

theorem cast_usize_u16_eq_pack (x : Std.Usize) (h : x.val < 65536) :
    UScalar.cast .U16 x = pack x.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U16 x (by simp only [UScalarTy.U16_numBits_eq]; omega)]
  rw [pack_u16_val h]

theorem array_index_usize_ok {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize)
    (h : i.val < n.val) :
    Array.index_usize v i = ok (arrGet v i.val) := by
  have hlen : i.val < v.val.length := by rw [v.property]; exact h
  simp only [Array.index_usize, Array.getElem?_Usize_eq, arrGet,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rfl

theorem array_update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) :
    Array.update v i x = ok (v.set i x) := by
  have hlen : i.val < v.val.length := by rw [v.property]; exact h
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlen]
  rfl

/-! ## Core Bitwise & Caller Check Refinement -/

theorem has_bit_eq (mask : Std.U64) (idx : Std.U8) :
    types.has_bit mask idx = ok (bitAt mask idx.val) := by
  unfold types.has_bit
  by_cases hge : 64 ≤ idx.val
  · have hcond : idx ≥ types.MAX_SEATS_U8 := by
      rw [ge_iff_le, UScalar.le_equiv, max_seats_u8_val]; exact hge
    simp only [hcond, ↓reduceIte]
    rw [bitAt_ge_64 hge]
  · have hlt : idx.val < 64 := by omega
    have hcond : ¬ (idx ≥ types.MAX_SEATS_U8) := by
      rw [ge_iff_le, UScalar.le_equiv, max_seats_u8_val]; omega
    simp only [hcond, ↓reduceIte]
    have hshr : (mask >>> idx) = ok (UScalar.mk (ty := .U64) (mask.bv.ushiftRight idx.val)) := by
      change UScalar.shiftRight_UScalar mask idx = _
      unfold UScalar.shiftRight_UScalar UScalar.shiftRight
      have hlt' : idx.val < UScalarTy.U64.numBits := by
        rw [UScalarTy.U64_numBits_eq]; exact hlt
      simp only [hlt', ↓reduceIte]
    rw [hshr, bind_ok, lift_eq_ok, bind_ok]
    congr 1
    let x : Std.U64 := UScalar.mk (ty := .U64) (mask.bv.ushiftRight idx.val) &&& 1#u64
    change (x != 0#u64) = bitAt mask idx.val
    have hxbit : ∀ j, j < 64 → bitAt x j = (decide (j = 0) && bitAt mask idx.val) := by
      intro j _
      change bitAt (UScalar.mk (ty := .U64) (mask.bv.ushiftRight idx.val) &&& 1#u64) j = _
      rw [bitAt_and, bitAt_one]
      have hsh : bitAt (UScalar.mk (ty := .U64) (mask.bv.ushiftRight idx.val)) j =
          bitAt mask (idx.val + j) := by
        simp only [bitAt, UScalar.bv_mk_apply, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight]
      rw [hsh]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]
    cases hm : bitAt mask idx.val
    · have hx0 : x = 0#u64 := by
        apply u64_eq_of_bitAt
        intro j hj
        rw [hxbit j hj, hm, bitAt_zero]
        simp
      rw [hx0]
      simp
    · have hxne : x ≠ 0#u64 := by
        intro heq
        have h0 := hxbit 0 (by decide)
        rw [heq, bitAt_zero, hm] at h0
        simp at h0
      exact bne_iff_ne.mpr hxne

theorem bit_of_eq (idx : Std.U8) :
    types.bit_of idx = ok (bitOfMask idx.val) := by
  unfold types.bit_of bitOfMask
  by_cases hge : 64 ≤ idx.val
  · have hcond : idx ≥ types.MAX_SEATS_U8 := by
      rw [ge_iff_le, UScalar.le_equiv, max_seats_u8_val]; exact hge
    have hnot : ¬ idx.val < 64 := by omega
    simp only [hcond, hnot, ↓reduceIte]
  · have hlt : idx.val < 64 := by omega
    have hcond : ¬ (idx ≥ types.MAX_SEATS_U8) := by
      rw [ge_iff_le, UScalar.le_equiv, max_seats_u8_val]; omega
    simp only [hcond, hlt, ↓reduceIte]
    change UScalar.shiftLeft_UScalar 1#u64 idx = ok ⟨(1#u64).bv <<< idx.val⟩
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    have hlt' : idx.val < UScalarTy.U64.numBits := by
      rw [UScalarTy.U64_numBits_eq]; exact hlt
    simp only [hlt', ↓reduceIte, BitVec.shiftLeft_eq]

theorem valid_seat_mask_eq (count : Std.U8) :
    types.valid_seat_mask count = ok (validSeatMask count.val) := by
  unfold types.valid_seat_mask validSeatMask
  by_cases h0 : count.val = 0
  · have hc0 : count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [hc0]
  · have hcne : count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hcne, h0, ↓reduceIte]
    by_cases hge : 64 ≤ count.val
    · have hcond : count ≥ types.MAX_SEATS_U8 := by
        rw [ge_iff_le, UScalar.le_equiv, max_seats_u8_val]; exact hge
      simp only [hcond, hge, ↓reduceIte]
    · have hlt : count.val < 64 := by omega
      have hcond : ¬ (count ≥ types.MAX_SEATS_U8) := by
        rw [ge_iff_le, UScalar.le_equiv, max_seats_u8_val]; omega
      simp only [hcond, hge, ↓reduceIte]
      have hshl : (1#u64 <<< count) =
          ok (UScalar.mk (ty := .U64) ((1#u64).bv.shiftLeft count.val)) := by
        change UScalar.shiftLeft_UScalar 1#u64 count = _
        unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
        have hlt' : count.val < UScalarTy.U64.numBits := by
          rw [UScalarTy.U64_numBits_eq]; exact hlt
        simp only [hlt', ↓reduceIte]
      rw [hshl, bind_ok]
      let s : Std.U64 := UScalar.mk (ty := .U64) ((1#u64).bv.shiftLeft count.val)
      have hpow_lt : 2 ^ count.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hlt
      have hsval : s.val = 2 ^ count.val := by
        change ((1#u64).bv.shiftLeft count.val).toNat = 2 ^ count.val
        rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]
        have h1 : (1#u64).bv.toNat = 1 := rfl
        rw [h1, Nat.shiftLeft_eq, Nat.one_mul, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hpow_lt]
      have hpos : (1#u64).val ≤ s.val := by
        have h1 : (1#u64).val = 1 := rfl
        rw [h1, hsval]; exact Nat.two_pow_pos count.val
      have hsub := usub_eq_ok s 1#u64 hpos
      rw [hsub]
      congr 1
      apply UScalar.eq_of_val_eq
      have h1 : (1#u64).val = 1 := rfl
      have hlt_sub : s.val - (1#u64).val < 2 ^ UScalarTy.U64.numBits := by
        rw [UScalarTy.U64_numBits_eq, hsval, h1]; omega
      rw [pack_val hlt_sub, hsval, h1]
      change 2 ^ count.val - 1 = (BitVec.ofNat 64 (2 ^ count.val - 1)).toNat
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega : 2 ^ count.val - 1 < 2 ^ 64)).symm

theorem check_caller_eq (g : types.PolicyGraph) (caller : Std.U8) :
    types.check_caller g caller = liftResult id (checkCallerSpec g caller) := by
  unfold types.check_caller checkCallerSpec
  by_cases h0 : g.seat_count.val = 0
  · have heq : g.seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : g.seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : g.seat_count.val > 64
    · have hcond : g.seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hcond, hgt, liftResult]
    · have hcond : ¬ (g.seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
      simp only [hcond, hor, ↓reduceIte]
      by_cases hcu : caller.val ≥ g.seat_count.val
      · have hcu' : caller ≥ g.seat_count := by
          rw [ge_iff_le, UScalar.le_equiv]; exact hcu
        simp [hcu', hcu, liftResult]
      · have hcu' : ¬ (caller ≥ g.seat_count) := by
          rw [ge_iff_le, UScalar.le_equiv]; exact hcu
        simp only [hcu', hcu, ↓reduceIte]
        rw [has_bit_eq, bind_ok]
        cases bitAt g.revoked_mask caller.val <;> simp [liftResult]

/-! ## FSPEC-001 & FSPEC-003 Visibility and Routing Refinement -/

theorem effective_observe_mask_eq (g : types.PolicyGraph) (caller : Std.U8) :
    visibility.effective_observe_mask g caller =
      liftResult id (effectiveObserveSpec g caller) := by
  unfold visibility.effective_observe_mask effectiveObserveSpec
  rw [check_caller_eq]
  cases hc : checkCallerSpec g caller with
  | error e =>
    simp [liftResult]
  | ok u =>
    cases u
    have hact : ActiveSeat g caller.val := (checkCallerSpec_ok_iff g caller).mp hc
    have hcal64 : caller.val < 64 := by
      obtain ⟨_, hsc64, hcal_lt, _⟩ := hact
      omega
    simp only [liftResult, id_eq, bind_ok, try_branch_ok, valid_seat_mask_eq,
      bit_of_eq, has_bit_eq, lift_eq_ok]
    unfold effectiveObserveRaw
    dsimp only
    cases hguest : bitAt g.is_guest caller.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hidx : (UScalar.cast .Usize caller).val < (64#usize).val := by
        simp [U8.cast_Usize_val_eq]; exact hcal64
      rw [array_index_usize_ok g.observe_grants _ hidx, U8.cast_Usize_val_eq]
      simp
    · simp only [↓reduceIte]
      have hidx : (UScalar.cast .Usize caller).val < (64#usize).val := by
        simp [U8.cast_Usize_val_eq]; exact hcal64
      rw [array_index_usize_ok g.gateway_target _ hidx, U8.cast_Usize_val_eq, bind_ok]
      set gw := arrGet g.gateway_target caller.val
      by_cases hgw_lt : gw.val < g.seat_count.val
      · have h1 : gw < g.seat_count := UScalar.lt_imp _ _ hgw_lt
        simp only [h1, hgw_lt, true_and, ↓reduceIte]
        by_cases hgw_ne : gw ≠ caller
        · have h2 : (gw != caller) = true := bne_iff_ne.mpr hgw_ne
          simp only [h2, eq_true hgw_ne, true_and, ↓reduceIte]
          cases h3 : bitAt g.is_gateway gw.val
          · simp
          · simp only [↓reduceIte, true_and]
            cases h4 : bitAt (validSeatMask g.seat_count.val &&& ~~~g.revoked_mask) gw.val
            · simp
            · simp only [↓reduceIte, true_and]
              rw [array_index_usize_ok g.observe_grants _ hidx, U8.cast_Usize_val_eq, bind_ok]
              cases h5 : bitAt (arrGet g.observe_grants caller.val) gw.val
              · simp
              · simp
        · have hgw_eq_c : gw = caller := Classical.not_not.mp hgw_ne
          simp [hgw_eq_c]
      · have h1 : ¬ (gw < g.seat_count) := by rw [UScalar.lt_equiv]; exact hgw_lt
        simp [h1, hgw_lt]

theorem can_observe_eq (g : types.PolicyGraph) (caller target : Std.U8) :
    visibility.can_observe g caller target =
      liftResult id (canObserveSpec g caller target) := by
  unfold visibility.can_observe canObserveSpec
  rw [effective_observe_mask_eq]
  cases effectiveObserveSpec g caller with
  | error e => simp [liftResult]
  | ok m => simp [liftResult, has_bit_eq]

theorem effective_message_mask_eq (g : types.PolicyGraph) (caller : Std.U8) :
    routing.effective_message_mask g caller =
      liftResult id (effectiveMessageSpec g caller) := by
  unfold routing.effective_message_mask effectiveMessageSpec
  rw [effective_observe_mask_eq]
  cases ho : effectiveObserveSpec g caller with
  | error e => simp [liftResult]
  | ok obs =>
    have hact : ActiveSeat g caller.val := by
      unfold effectiveObserveSpec at ho
      cases hc : checkCallerSpec g caller with
      | error _ => rw [hc] at ho; cases ho
      | ok u => cases u; exact (checkCallerSpec_ok_iff g caller).mp hc
    have hidx : (UScalar.cast .Usize caller).val < (64#usize).val := by
      obtain ⟨_, hsc64, hcal_lt, _⟩ := hact
      simp [U8.cast_Usize_val_eq]; omega
    simp only [liftResult, id_eq, bind_ok, try_branch_ok, lift_eq_ok, bit_of_eq]
    rw [array_index_usize_ok g.message_grants _ hidx, U8.cast_Usize_val_eq]
    simp

theorem check_route_eq (g : types.PolicyGraph) (caller target : Std.U8) :
    routing.check_route g caller target =
      liftResult id (checkRouteSpec g caller target) := by
  unfold routing.check_route checkRouteSpec
  rw [effective_observe_mask_eq]
  cases ho : effectiveObserveSpec g caller with
  | error e => simp [liftResult]
  | ok obs =>
    simp only [liftResult, id_eq, bind_ok, try_branch_ok]
    rw [effective_message_mask_eq]
    cases hm : effectiveMessageSpec g caller with
    | error e => simp [liftResult]
    | ok msg =>
      have hact : ActiveSeat g caller.val := by
        unfold effectiveObserveSpec at ho
        cases hc : checkCallerSpec g caller with
        | error _ => rw [hc] at ho; cases ho
        | ok u => cases u; exact (checkCallerSpec_ok_iff g caller).mp hc
      simp only [liftResult, id_eq, bind_ok, try_branch_ok]
      by_cases hself : target = caller
      · simp [hself, liftResult]
      · simp only [hself, false_or, ↓reduceIte]
        by_cases hoob : target.val ≥ g.seat_count.val
        · have hoob' : target ≥ g.seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hoob
          simp [hoob', hoob, liftResult]
        · have hoob' : ¬ (target ≥ g.seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hoob
          simp only [hoob', hoob, false_or, ↓reduceIte]
          rw [has_bit_eq, bind_ok]
          cases hobs : bitAt obs target.val
          · simp [liftResult]
          · simp only [Bool.true_eq_false, ↓reduceIte]
            rw [has_bit_eq, bind_ok]
            cases hmsg : bitAt msg target.val
            · simp [liftResult]
            · simp only [Bool.true_eq_false, ↓reduceIte]
              rw [has_bit_eq, bind_ok]
              cases hguest : bitAt g.is_guest caller.val
              · simp only [Bool.false_eq_true, ↓reduceIte, lift_eq_ok, bind_ok]
                have hidx : (UScalar.cast .Usize caller).val < (64#usize).val := by
                  obtain ⟨_, hsc64, hcal_lt, _⟩ := hact
                  simp [U8.cast_Usize_val_eq]; omega
                rw [array_index_usize_ok g.supervisors _ hidx, U8.cast_Usize_val_eq, bind_ok]
                split_ifs <;> simp [liftResult]
              · simp [liftResult]

theorem check_local_route_eq (caller_is_guest target_is_self target_matches_gateway
    target_is_supervisor target_observed target_messageable : Bool) :
    routing.check_local_route caller_is_guest target_is_self target_matches_gateway
      target_is_supervisor target_observed target_messageable =
    liftResult id (checkLocalRouteSpec caller_is_guest target_is_self target_matches_gateway
      target_is_supervisor target_observed target_messageable) := by
  unfold routing.check_local_route checkLocalRouteSpec
  cases target_is_self <;> cases caller_is_guest <;> cases target_matches_gateway <;>
    cases target_is_supervisor <;> cases target_observed <;> cases target_messageable <;>
    rfl

theorem collect_guide_peers_loop_eq (peer_mask : Std.U64)
    (guide_peers : Array Std.U8 6#usize) (vis_cnt guide_cnt : Std.U8) (i : Std.Usize)
    (hi : i.val ≤ 64) (hvc : vis_cnt.val ≤ i.val)
    (hgc6 : guide_cnt.val ≤ 6) (hgc_le : guide_cnt.val ≤ vis_cnt.val) :
    visibility.collect_guide_peers_loop peer_mask guide_peers vis_cnt guide_cnt i =
      ok (collectPeersSpec peer_mask guide_peers vis_cnt guide_cnt i.val) := by
  let inv : (Array Std.U8 6#usize × Std.U8 × Std.U8 × Std.Usize) → Prop :=
    fun (_, vc, gc, idx) => idx.val ≤ 64 ∧ vc.val ≤ idx.val ∧ gc.val ≤ 6 ∧ gc.val ≤ vc.val
  let measure : (Array Std.U8 6#usize × Std.U8 × Std.U8 × Std.Usize) → Nat :=
    fun (_, _, _, idx) => 64 - idx.val
  let spec : (Array Std.U8 6#usize × Std.U8 × Std.U8 × Std.Usize) →
      (Array Std.U8 6#usize × Std.U8 × Std.U8) :=
    fun (gp, vc, gc, idx) => collectPeersSpec peer_mask gp vc gc idx.val
  unfold visibility.collect_guide_peers_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨gp, vc, gc, idx⟩ ⟨hidx64, hvc_le, hgc_6, hgc_vc⟩
    unfold visibility.collect_guide_peers_loop.body
    by_cases hlt : idx.val < 64
    · left
      have hlt' : idx < types.MAX_SEATS := by
        rw [UScalar.lt_equiv, max_seats_val]; exact hlt
      have hseat : UScalar.cast .U8 idx = pack idx.val := cast_usize_u8_eq_pack idx (by omega)
      have hseat_val : (UScalar.cast .U8 idx).val = idx.val := by rw [hseat, pack_u8_val (by omega)]
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, lift_eq_ok, bind_ok, has_bit_eq, hseat_val]
      cases hbit : bitAt peer_mask idx.val
      · refine ⟨(gp, vc, gc, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hi1]
        · exact ⟨by omega, by omega, hgc_6, hgc_vc⟩
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hi1_val]
          conv_rhs => unfold collectPeersSpec
          simp [hlt, hbit]
      · have hvc1 : vc + 1#u8 = ok (pack (vc.val + 1)) := u8_add_one_eq vc (by omega)
        have hvc1_val : (pack (ty := .U8) (vc.val + 1)).val = vc.val + 1 := pack_u8_val (by omega)
        by_cases hgc_lt : gc.val < 6
        · have hgc_lt' : gc < types.MAX_GUIDE_PEERS_U8 := by
            rw [UScalar.lt_equiv, max_guide_peers_u8_val]; exact hgc_lt
          have hupd : Array.update gp (UScalar.cast .Usize gc) (UScalar.cast .U8 idx) =
              ok (gp.set (UScalar.cast .Usize gc) (pack idx.val)) := by
            rw [hseat]
            exact array_update_ok gp (UScalar.cast .Usize gc) (pack idx.val)
              (by simp [U8.cast_Usize_val_eq]; exact hgc_lt)
          have hgc1 : gc + 1#u8 = ok (pack (gc.val + 1)) := u8_add_one_eq gc (by omega)
          have hgc1_val : (pack (ty := .U8) (gc.val + 1)).val = gc.val + 1 := pack_u8_val (by omega)
          refine ⟨(gp.set (UScalar.cast .Usize gc) (pack idx.val),
              pack (vc.val + 1), pack (gc.val + 1), pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [hvc1, hgc_lt', hupd, hgc1, hi1]
          · exact ⟨by omega, by omega, by omega, by omega⟩
          · dsimp only [measure]; omega
          · dsimp only [spec]
            rw [hi1_val]
            conv_rhs => unfold collectPeersSpec
            simp [hlt, hbit, hgc_lt]
        · have hgc_lt' : ¬ (gc < types.MAX_GUIDE_PEERS_U8) := by
            rw [UScalar.lt_equiv, max_guide_peers_u8_val]; exact hgc_lt
          refine ⟨(gp, pack (vc.val + 1), gc, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [hvc1, hgc_lt', hi1]
          · exact ⟨by omega, by omega, hgc_6, by omega⟩
          · dsimp only [measure]; omega
          · dsimp only [spec]
            rw [hi1_val]
            conv_rhs => unfold collectPeersSpec
            simp [hlt, hbit, hgc_lt]
    · right
      have hlt' : ¬ (idx < types.MAX_SEATS) := by
        rw [UScalar.lt_equiv, max_seats_val]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold collectPeersSpec
      simp [hlt]
  · exact ⟨hi, hvc, hgc6, hgc_le⟩

theorem collect_guide_peers_eq (peer_mask : Std.U64) :
    visibility.collect_guide_peers peer_mask =
      ok (collectPeersSpec peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0) := by
  unfold visibility.collect_guide_peers
  simpa using collect_guide_peers_loop_eq peer_mask _ 0#u8 0#u8 0#usize
    (by simp) (by simp) (by simp) (by simp)

private theorem bind_collect_peers_proj {α : Type}
    (f : Array Std.U8 6#usize → Std.U8 → Std.U8 → α) (peerVal : Std.U64) :
    Std.bind (visibility.collect_guide_peers peerVal)
      (fun (gp, vc, gc) => ok (f gp vc gc)) =
    let cp := collectPeersSpec peerVal (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0
    ok (f cp.1 cp.2.1 cp.2.2) := by
  let k : Array Std.U8 6#usize × Std.U8 × Std.U8 → Result α :=
    fun (gp, vc, gc) => ok (f gp vc gc)
  let cp := collectPeersSpec peerVal (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0
  have hmatch : ∀ (p : Array Std.U8 6#usize × Std.U8 × Std.U8),
      k p = ok (f p.1 p.2.1 p.2.2) := by
    rintro ⟨gp, vc, gc⟩
    rfl
  exact Eq.trans
    (congrArg (fun m => Std.bind m k) (collect_guide_peers_eq peerVal))
    (Eq.trans (bind_ok cp k) (hmatch cp))

theorem project_view_eq (g : types.PolicyGraph) (caller : Std.U8) :
    visibility.project_view g caller = liftResult id (projectViewSpec g caller) := by
  unfold visibility.project_view projectViewSpec
  rw [effective_observe_mask_eq]
  cases hc : checkCallerSpec g caller with
  | error e =>
    simp [effectiveObserveSpec, hc, liftResult]
  | ok u =>
    cases u
    have hact : ActiveSeat g caller.val := (checkCallerSpec_ok_iff g caller).mp hc
    have hcal64 : caller.val < 64 := by
      obtain ⟨_, hsc64, hcal_lt, _⟩ := hact
      omega
    have hidx : (UScalar.cast .Usize caller).val < (64#usize).val := by
      simp [U8.cast_Usize_val_eq]; exact hcal64
    simp only [effectiveObserveSpec, hc, liftResult, id_eq, bind_ok, try_branch_ok]
    rw [effective_message_mask_eq]
    simp only [effectiveMessageSpec, effectiveObserveSpec, hc, liftResult, id_eq, bind_ok,
      try_branch_ok, has_bit_eq, lift_eq_ok]
    unfold projectViewRaw
    dsimp only
    cases hguest : bitAt g.is_guest caller.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [array_index_usize_ok g.supervisors _ hidx, U8.cast_Usize_val_eq, bind_ok]
      set raw_sup := arrGet g.supervisors caller.val
      have hsup_eq :
          (if raw_sup < g.seat_count then
            if raw_sup != caller then
              if bitAt (effectiveObserveRaw g caller) raw_sup.val = true then ok raw_sup else ok types.NO_SEAT
            else ok types.NO_SEAT
          else ok types.NO_SEAT) =
          ok (if raw_sup.val < g.seat_count.val ∧ raw_sup ≠ caller ∧
                bitAt (effectiveObserveRaw g caller) raw_sup.val then raw_sup else types.NO_SEAT) := by
        by_cases h1 : raw_sup.val < g.seat_count.val
        · have h1' : raw_sup < g.seat_count := UScalar.lt_imp _ _ h1
          simp only [h1', h1, true_and, ↓reduceIte]
          by_cases h2 : raw_sup ≠ caller
          · simp only [bne_iff_ne.mpr h2, eq_true h2, true_and, ↓reduceIte]
            cases bitAt (effectiveObserveRaw g caller) raw_sup.val <;> simp
          · have heqc : raw_sup = caller := Classical.not_not.mp h2
            simp [heqc]
        · have h1' : ¬ (raw_sup < g.seat_count) := by rw [UScalar.lt_equiv]; exact h1
          simp [h1', h1]
      rw [hsup_eq, bind_ok]
      simp only [bit_of_eq, bind_ok]
      let supVal := if raw_sup.val < g.seat_count.val ∧ raw_sup ≠ caller ∧
        bitAt (effectiveObserveRaw g caller) raw_sup.val = true then raw_sup else types.NO_SEAT
      let peerVal := (effectiveObserveRaw g caller &&& ~~~bitOfMask caller.val) &&& ~~~bitOfMask supVal.val
      change
        Std.bind (visibility.collect_guide_peers peerVal)
          (fun (guide_peers, visible_peer_count, guide_peer_count) =>
            ok (core.result.Result.Ok (E := types.CoreError)
              (types.ProjectedView.mk caller false supVal types.NO_SEAT
                (effectiveObserveRaw g caller) peerVal (effectiveMessageRaw g caller)
                visible_peer_count (decide (visible_peer_count > types.MAX_GUIDE_PEERS_U8))
                guide_peers guide_peer_count))) = _
      exact bind_collect_peers_proj
        (fun gp vc gc => core.result.Result.Ok (E := types.CoreError)
          (types.ProjectedView.mk caller false supVal types.NO_SEAT
            (effectiveObserveRaw g caller) peerVal (effectiveMessageRaw g caller)
            vc (decide (vc > types.MAX_GUIDE_PEERS_U8)) gp gc))
        peerVal
    · simp only [↓reduceIte]
      rw [array_index_usize_ok g.gateway_target _ hidx, U8.cast_Usize_val_eq, bind_ok]
      set gw := arrGet g.gateway_target caller.val
      have hgw_eq :
          (if gw < g.seat_count then
            if gw != caller then
              if bitAt g.is_gateway gw.val = true then
                if bitAt g.revoked_mask gw.val = true then ok (types.NO_SEAT, types.NO_SEAT)
                else do
                  let i2 ← if bitAt (effectiveObserveRaw g caller) gw.val = true then ok gw else ok types.NO_SEAT
                  ok (types.NO_SEAT, i2)
              else ok (types.NO_SEAT, types.NO_SEAT)
            else ok (types.NO_SEAT, types.NO_SEAT)
          else ok (types.NO_SEAT, types.NO_SEAT)) =
          ok (types.NO_SEAT,
            if gw.val < g.seat_count.val ∧ gw ≠ caller ∧ bitAt g.is_gateway gw.val ∧
               bitAt g.revoked_mask gw.val = false ∧ bitAt (effectiveObserveRaw g caller) gw.val
            then gw else types.NO_SEAT) := by
        by_cases h1 : gw.val < g.seat_count.val
        · have h1' : gw < g.seat_count := UScalar.lt_imp _ _ h1
          simp only [h1', h1, true_and, ↓reduceIte]
          by_cases h2 : gw ≠ caller
          · simp only [bne_iff_ne.mpr h2, eq_true h2, true_and, ↓reduceIte]
            cases h3 : bitAt g.is_gateway gw.val
            · simp
            · simp only [↓reduceIte, true_and]
              cases h4 : bitAt g.revoked_mask gw.val
              · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
                cases bitAt (effectiveObserveRaw g caller) gw.val <;> simp
              · simp
          · have heqc : gw = caller := Classical.not_not.mp h2
            simp [heqc]
        · have h1' : ¬ (gw < g.seat_count) := by rw [UScalar.lt_equiv]; exact h1
          simp [h1', h1]
      rw [hgw_eq, bind_ok]
      let gwVal := if gw.val < g.seat_count.val ∧ gw ≠ caller ∧ bitAt g.is_gateway gw.val = true ∧
        bitAt g.revoked_mask gw.val = false ∧ bitAt (effectiveObserveRaw g caller) gw.val = true
        then gw else types.NO_SEAT
      change
        Std.bind (ok (types.NO_SEAT, gwVal, 0#u64))
          (fun (supervisor, gateway, peer_mask) =>
            Std.bind (visibility.collect_guide_peers peer_mask)
              (fun (guide_peers, visible_peer_count, guide_peer_count) =>
                ok (core.result.Result.Ok (E := types.CoreError)
                  (types.ProjectedView.mk caller true supervisor gateway
                    (effectiveObserveRaw g caller) peer_mask (effectiveMessageRaw g caller)
                    visible_peer_count (decide (visible_peer_count > types.MAX_GUIDE_PEERS_U8))
                    guide_peers guide_peer_count)))) = _
      rw [bind_ok]
      change
        Std.bind (visibility.collect_guide_peers 0#u64)
          (fun (guide_peers, visible_peer_count, guide_peer_count) =>
            ok (core.result.Result.Ok (E := types.CoreError)
              (types.ProjectedView.mk caller true types.NO_SEAT gwVal
                (effectiveObserveRaw g caller) 0#u64 (effectiveMessageRaw g caller)
                visible_peer_count (decide (visible_peer_count > types.MAX_GUIDE_PEERS_U8))
                guide_peers guide_peer_count))) = _
      exact bind_collect_peers_proj
        (fun gp vc gc => core.result.Result.Ok (E := types.CoreError)
          (types.ProjectedView.mk caller true types.NO_SEAT gwVal
            (effectiveObserveRaw g caller) 0#u64 (effectiveMessageRaw g caller)
            vc (decide (vc > types.MAX_GUIDE_PEERS_U8)) gp gc))
        0#u64

/-! ## FSPEC-002 Supervision, Policy & Escalation Refinement -/

theorem check_supervisor_bounds_loop_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize)
    (count : Std.Usize) (err_code : Std.U8) (i : Std.Usize)
    (hsc : seat_count.val ≤ 64) (hcnt : count.val = seat_count.val) (hi : i.val ≤ count.val) :
    supervision.check_supervisor_bounds_loop seat_count supervisors count err_code i =
      ok (checkSupBoundsSpec seat_count.val supervisors err_code i.val) := by
  let inv : (Std.U8 × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ count.val
  let measure : (Std.U8 × Std.Usize) → Nat := fun (_, idx) => count.val - idx.val
  let spec : (Std.U8 × Std.Usize) → Std.U8 :=
    fun (ec, idx) => checkSupBoundsSpec seat_count.val supervisors ec idx.val
  unfold supervision.check_supervisor_bounds_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨ec, idx⟩ hidx
    unfold supervision.check_supervisor_bounds_loop.body
    by_cases hlt : idx.val < count.val
    · left
      have hlt' : idx < count := UScalar.lt_imp _ _ hlt
      have hltN : idx.val < seat_count.val := by omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte]
      by_cases hec : ec = 0#u8
      · have hseat : UScalar.cast .U8 idx = pack idx.val := cast_usize_u8_eq_pack idx (by omega)
        have hseat_val : (UScalar.cast .U8 idx).val = idx.val := by rw [hseat, pack_u8_val (by omega)]
        have hidx64 : idx.val < (64#usize).val := by simp; omega
        simp only [hec, ↓reduceIte, lift_eq_ok, bind_ok,
          array_index_usize_ok supervisors idx hidx64]
        set sup := arrGet supervisors idx.val
        let ec' : Std.U8 :=
          if sup.val ≠ 255 ∧ sup.val ≥ seat_count.val then 1#u8
          else if sup.val = idx.val then 2#u8
          else 0#u8
        have hstep_eq :
            (if sup != types.NO_SEAT then
              if sup >= seat_count then ok 1#u8
              else if sup = UScalar.cast .U8 idx then ok 2#u8 else ok 0#u8
            else if sup = UScalar.cast .U8 idx then ok 2#u8 else ok 0#u8) = ok ec' := by
          dsimp only [ec']
          by_cases hno : sup.val = 255
          · have hsupNo : sup = types.NO_SEAT := UScalar.eq_of_val_eq (by rw [no_seat_val]; exact hno)
            have hneSeat : types.NO_SEAT ≠ UScalar.cast .U8 idx := by
              intro heq; have hv := UScalar.val_eq_of_eq heq; rw [no_seat_val, hseat_val] at hv; omega
            have hneIdx : idx.val ≠ 255 := by omega
            simp [hsupNo, hneSeat, hneIdx]
          · have hsupNo : sup ≠ types.NO_SEAT := fun h => hno (by rw [← no_seat_val]; exact UScalar.val_eq_of_eq h)
            simp only [bne_iff_ne.mpr hsupNo, hno, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
            by_cases hge : sup.val ≥ seat_count.val
            · have hge' : sup ≥ seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hge
              simp [hge', hge]
            · have hge' : ¬ (sup ≥ seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hge
              simp only [hge', hge, ↓reduceIte]
              by_cases hself : sup.val = idx.val
              · have hself' : sup = UScalar.cast .U8 idx := UScalar.eq_of_val_eq (by rw [hseat_val]; exact hself)
                simp only [hself', hseat_val, ↓reduceIte]
              · have hself' : sup ≠ UScalar.cast .U8 idx := fun h => hself (by rw [← hseat_val]; exact UScalar.val_eq_of_eq h)
                simp [hself', hself]
        refine ⟨(ec', pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · rw [hstep_eq, bind_ok, hi1, bind_ok]
        · dsimp only [inv]; omega
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hi1_val]
          conv_rhs => unfold checkSupBoundsSpec
          simp [hltN, hec, ec', sup]
      · refine ⟨(ec, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hec, hi1]
        · dsimp only [inv]; omega
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hi1_val]
          conv_rhs => unfold checkSupBoundsSpec
          simp [hltN, hec]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hlt
      have hltN : ¬ (idx.val < seat_count.val) := by omega
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold checkSupBoundsSpec
      simp [hltN]
  · exact hi

theorem check_supervisor_bounds_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize) :
    supervision.check_supervisor_bounds seat_count supervisors =
      liftResult id (checkSupBoundsVerdict seat_count supervisors) := by
  unfold supervision.check_supervisor_bounds checkSupBoundsVerdict
  by_cases h0 : seat_count.val = 0
  · have heq : seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : seat_count.val > 64
    · have hgt' : seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by omega
      simp only [hgt', hor, ↓reduceIte, lift_eq_ok, bind_ok]
      rw [check_supervisor_bounds_loop_eq seat_count supervisors _ 0#u8 0#usize
        (by omega) (U8.cast_Usize_val_eq seat_count) (by simp)]
      simp only [zero_usize_val, bind_ok]
      split_ifs <;> simp [liftResult]

theorem walk_to_root_loop_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize)
    (cur status depth steps : Std.U8)
    (hsc : seat_count.val ≤ 64) (hcur : cur.val < seat_count.val) (hsteps : steps.val ≤ seat_count.val) :
    supervision.walk_to_root_loop seat_count supervisors cur status depth steps =
      ok (walkToRootSpec seat_count.val supervisors cur status depth steps.val) := by
  let inv : (Std.U8 × Std.U8 × Std.U8 × Std.U8) → Prop :=
    fun (c, _, _, st) => c.val < seat_count.val ∧ st.val ≤ seat_count.val
  let measure : (Std.U8 × Std.U8 × Std.U8 × Std.U8) → Nat :=
    fun (_, _, _, st) => seat_count.val - st.val
  let spec : (Std.U8 × Std.U8 × Std.U8 × Std.U8) → (Std.U8 × Std.U8) :=
    fun (c, s, d, st) => walkToRootSpec seat_count.val supervisors c s d st.val
  unfold supervision.walk_to_root_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨c, s, d, st⟩ ⟨hc_lt, hst_le⟩
    unfold supervision.walk_to_root_loop.body
    by_cases hlt : st.val < seat_count.val
    · left
      have hlt' : st < seat_count := UScalar.lt_imp _ _ hlt
      have hst1 : st + 1#u8 = ok (pack (st.val + 1)) := u8_add_one_eq st (by omega)
      have hst1_val : (pack (ty := .U8) (st.val + 1)).val = st.val + 1 := pack_u8_val (by omega)
      simp only [hlt', ↓reduceIte]
      by_cases hs0 : s = 0#u8
      · have hidx : (UScalar.cast .Usize c).val < (64#usize).val := by
          simp [U8.cast_Usize_val_eq]; omega
        simp only [hs0, ↓reduceIte, lift_eq_ok, bind_ok,
          array_index_usize_ok supervisors _ hidx, U8.cast_Usize_val_eq]
        set p := arrGet supervisors c.val
        by_cases hpNo : p = types.NO_SEAT
        · refine ⟨(c, 1#u8, pack (st.val + 1), pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [hpNo, hst1]
          · exact ⟨hc_lt, by omega⟩
          · dsimp only [measure]; omega
          · dsimp only [spec]
            rw [hst1_val]
            conv_rhs => unfold walkToRootSpec
            simp [hlt, hs0, hpNo, p]
        · simp only [hpNo, ↓reduceIte]
          by_cases hpGe : p.val ≥ seat_count.val
          · have hpGe' : p ≥ seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hpGe
            refine ⟨(c, 2#u8, d, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp [hpGe', hst1]
            · exact ⟨hc_lt, by omega⟩
            · dsimp only [measure]; omega
            · dsimp only [spec]
              rw [hst1_val]
              conv_rhs => unfold walkToRootSpec
              simp [hlt, hs0, hpNo, hpGe, p]
          · have hpGe' : ¬ (p ≥ seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hpGe
            simp only [hpGe', ↓reduceIte]
            by_cases hpSelf : p = c
            · refine ⟨(c, 3#u8, d, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
              · simp [hpSelf, hst1]
              · exact ⟨hc_lt, by omega⟩
              · dsimp only [measure]; omega
              · dsimp only [spec]
                rw [hst1_val]
                conv_rhs => unfold walkToRootSpec
                have hcNo : c ≠ types.NO_SEAT := hpSelf ▸ hpNo
                have hcGe : ¬ (c.val ≥ seat_count.val) := by omega
                simp [hlt, hcNo, hcGe, hpSelf, p]
            · refine ⟨(p, 0#u8, d, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
              · simp [hpSelf, hst1]
              · exact ⟨by omega, by omega⟩
              · dsimp only [measure]; omega
              · dsimp only [spec]
                rw [hst1_val]
                conv_rhs => unfold walkToRootSpec
                simp [hlt, hs0, hpNo, hpGe, hpSelf, p]
      · refine ⟨(c, s, d, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hs0, hst1]
        · exact ⟨hc_lt, by omega⟩
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hst1_val]
          conv_rhs => unfold walkToRootSpec
          simp [hlt, hs0]
    · right
      have hlt' : ¬ (st < seat_count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold walkToRootSpec
      simp [hlt]
  · exact ⟨hcur, hsteps⟩

theorem walk_to_root_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize) (start : Std.U8) :
    supervision.walk_to_root seat_count supervisors start =
      liftResult id (walkToRootVerdict seat_count supervisors start) := by
  unfold supervision.walk_to_root walkToRootVerdict
  by_cases h0 : seat_count.val = 0
  · have heq : seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : seat_count.val > 64
    · have hgt' : seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by omega
      simp only [hgt', hor, ↓reduceIte]
      by_cases hst : start.val ≥ seat_count.val
      · have hst' : start ≥ seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hst
        simp [hst', hst, liftResult]
      · have hst' : ¬ (start ≥ seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hst
        simp only [hst', hst, ↓reduceIte]
        rw [walk_to_root_loop_eq seat_count supervisors start 0#u8 0#u8 0#u8
          (by omega) (by omega) (by simp)]
        simp only [bind_ok]
        have h0u8 : (0#u8).val = 0 := rfl
        rw [h0u8]
        rcases walkToRootSpec seat_count.val supervisors start 0#u8 0#u8 0 with ⟨status, depth⟩
        dsimp only
        split_ifs <;> simp_all [liftResult]

private def verdictToCore {α : Type} : Verdict α → core.result.Result α types.CoreError
  | .ok v => .Ok v
  | .error e => .Err e

private theorem liftResult_id_eq {α : Type} (v : Verdict α) :
    liftResult id v = ok (verdictToCore v) := by
  cases v <;> rfl

theorem check_supervisor_acyclic_loop_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize)
    (count : Std.Usize) (first_err : Verdict Unit) (i : Std.Usize)
    (hsc1 : 1 ≤ seat_count.val) (hsc64 : seat_count.val ≤ 64)
    (hcnt : count.val = seat_count.val) (hi : i.val ≤ count.val) :
    supervision.check_supervisor_acyclic_loop seat_count supervisors count
      (verdictToCore first_err) i =
      ok (verdictToCore (checkSupAcyclicSpec seat_count supervisors first_err i.val)) := by
  let inv : (core.result.Result Unit types.CoreError × Std.Usize) → Prop :=
    fun (_, idx) => idx.val ≤ count.val
  let measure : (core.result.Result Unit types.CoreError × Std.Usize) → Nat :=
    fun (_, idx) => count.val - idx.val
  let toVerdict : core.result.Result Unit types.CoreError → Verdict Unit
    | .Ok u => .ok u
    | .Err e => .error e
  let spec : (core.result.Result Unit types.CoreError × Std.Usize) →
      core.result.Result Unit types.CoreError :=
    fun (fe, idx) => verdictToCore (checkSupAcyclicSpec seat_count supervisors (toVerdict fe) idx.val)
  have hround : toVerdict (verdictToCore first_err) = first_err := by
    cases first_err <;> rfl
  conv_rhs => rw [← hround]
  unfold supervision.check_supervisor_acyclic_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨fe, idx⟩ hidx
    unfold supervision.check_supervisor_acyclic_loop.body
    by_cases hlt : idx.val < count.val
    · left
      have hlt' : idx < count := UScalar.lt_imp _ _ hlt
      have hltN : idx.val < seat_count.val := by omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      have hcast : UScalar.cast .U8 idx = pack idx.val := cast_usize_u8_eq_pack idx (by omega)
      simp only [hlt', ↓reduceIte]
      cases fe with
      | Err e =>
        refine ⟨(.Err e, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hi1]
        · dsimp only [inv]; omega
        · dsimp only [measure]; omega
        · dsimp only [spec, toVerdict]
          rw [hi1_val]
          conv_rhs => unfold checkSupAcyclicSpec
          simp [hltN]
      | Ok u =>
        cases u
        simp only [lift_eq_ok, bind_ok, hcast, walk_to_root_eq, liftResult_id_eq]
        cases hw : walkToRootVerdict seat_count supervisors (pack idx.val) with
        | ok d =>
          refine ⟨(.Ok (), pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [verdictToCore, hi1]
          · dsimp only [inv]; omega
          · dsimp only [measure]; omega
          · dsimp only [spec, toVerdict]
            rw [hi1_val]
            conv_rhs => unfold checkSupAcyclicSpec
            simp [hltN, hw]
        | error e =>
          refine ⟨(.Err e, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [verdictToCore, hi1]
          · dsimp only [inv]; omega
          · dsimp only [measure]; omega
          · dsimp only [spec, toVerdict]
            rw [hi1_val]
            conv_rhs => unfold checkSupAcyclicSpec
            simp [hltN, hw]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hlt
      have hltN : ¬ (idx.val < seat_count.val) := by omega
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold checkSupAcyclicSpec
      simp only [hltN, ↓reduceDIte]
      cases fe <;> rfl
  · exact hi

theorem check_supervisor_acyclic_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize) :
    supervision.check_supervisor_acyclic seat_count supervisors =
      liftResult id (checkSupAcyclicVerdict seat_count supervisors) := by
  unfold supervision.check_supervisor_acyclic checkSupAcyclicVerdict
  by_cases h0 : seat_count.val = 0
  · have heq : seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : seat_count.val > 64
    · have hgt' : seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by omega
      simp only [hgt', hor, ↓reduceIte, lift_eq_ok, bind_ok]
      rw [liftResult_id_eq]
      simpa [verdictToCore] using check_supervisor_acyclic_loop_eq seat_count supervisors _ (.ok ()) 0#usize
        (by omega) (by omega) (U8.cast_Usize_val_eq seat_count) (by simp)

theorem validate_supervision_eq (seat_count : Std.U8) (supervisors : Array Std.U8 64#usize) :
    supervision.validate_supervision seat_count supervisors =
      liftResult id (validateSupervisionSpec seat_count supervisors) := by
  unfold supervision.validate_supervision validateSupervisionSpec
  by_cases h0 : seat_count.val = 0
  · have heq : seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : seat_count.val > 64
    · have hgt' : seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (seat_count.val = 0 ∨ seat_count.val > 64) := by omega
      simp only [hgt', hor, ↓reduceIte, check_supervisor_bounds_eq]
      cases hb : checkSupBoundsVerdict seat_count supervisors with
      | error e => simp [liftResult]
      | ok u =>
        cases u
        simp only [liftResult, id_eq, bind_ok, try_branch_ok, check_supervisor_acyclic_eq]
        cases checkSupAcyclicVerdict seat_count supervisors with
        | error e => simp [liftResult]
        | ok u2 => cases u2; simp [liftResult]

theorem check_grant_bounds_loop_eq (obs msg : Array Std.U64 64#usize) (invalid : Std.U64)
    (count : Std.Usize) (ok1 : Bool) (i : Std.Usize)
    (hcnt : count.val ≤ 64) (hi : i.val ≤ count.val) :
    supervision.check_grant_bounds_loop obs msg invalid count ok1 i =
      ok (ok1 && grantBoundsOk obs msg invalid count.val i.val) := by
  let inv : (Bool × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ count.val
  let measure : (Bool × Std.Usize) → Nat := fun (_, idx) => count.val - idx.val
  let spec : (Bool × Std.Usize) → Bool :=
    fun (b, idx) => b && grantBoundsOk obs msg invalid count.val idx.val
  unfold supervision.check_grant_bounds_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, idx⟩ hidx
    unfold supervision.check_grant_bounds_loop.body
    by_cases hlt : idx.val < count.val
    · left
      have hlt' : idx < count := UScalar.lt_imp _ _ hlt
      have hidx64 : idx.val < (64#usize).val := by simp; omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, array_index_usize_ok obs idx hidx64, lift_eq_ok, bind_ok]
      let ok2 : Bool :=
        b && (((arrGet obs idx.val &&& invalid) == 0#u64) &&
              ((arrGet msg idx.val &&& invalid) == 0#u64))
      have hstep_eq :
          (if (arrGet obs idx.val &&& invalid) != 0#u64 then ok false
           else do
             let i3 ← Array.index_usize msg idx
             if (i3 &&& invalid) != 0#u64 then ok false else ok b) = ok ok2 := by
        dsimp only [ok2]
        by_cases h1 : (arrGet obs idx.val &&& invalid) = 0#u64
        · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            array_index_usize_ok msg idx hidx64, bind_ok, beq_self_eq_true,
            Bool.true_and]
          by_cases h2 : (arrGet msg idx.val &&& invalid) = 0#u64
          · simp [h2]
          · simp [bne_iff_ne.mpr h2, h2]
        · simp [bne_iff_ne.mpr h1, beq_iff_eq, h1]
      refine ⟨(ok2, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq, bind_ok, hi1, bind_ok]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, ok2]
        rw [hi1_val]
        conv_rhs => unfold grantBoundsOk
        simp only [hlt, ↓reduceDIte, Bool.and_assoc]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold grantBoundsOk
      simp [hlt]
  · exact hi

theorem check_message_implies_observe_loop_eq (obs msg : Array Std.U64 64#usize)
    (count : Std.Usize) (ok1 : Bool) (i : Std.Usize)
    (hcnt : count.val ≤ 64) (hi : i.val ≤ count.val) :
    supervision.check_message_implies_observe_loop obs msg count ok1 i =
      ok (ok1 && msgImpliesObsOk obs msg count.val i.val) := by
  let inv : (Bool × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ count.val
  let measure : (Bool × Std.Usize) → Nat := fun (_, idx) => count.val - idx.val
  let spec : (Bool × Std.Usize) → Bool :=
    fun (b, idx) => b && msgImpliesObsOk obs msg count.val idx.val
  unfold supervision.check_message_implies_observe_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, idx⟩ hidx
    unfold supervision.check_message_implies_observe_loop.body
    by_cases hlt : idx.val < count.val
    · left
      have hlt' : idx < count := UScalar.lt_imp _ _ hlt
      have hidx64 : idx.val < (64#usize).val := by simp; omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, array_index_usize_ok msg idx hidx64,
        array_index_usize_ok obs idx hidx64, lift_eq_ok, bind_ok]
      let ok2 : Bool := b && ((arrGet msg idx.val &&& ~~~arrGet obs idx.val) == 0#u64)
      have hstep_eq :
          (if (arrGet msg idx.val &&& ~~~arrGet obs idx.val) != 0#u64 then ok false else ok b) =
          ok ok2 := by
        dsimp only [ok2]
        by_cases h0 : (arrGet msg idx.val &&& ~~~arrGet obs idx.val) = 0#u64
        · simp [h0]
        · simp [bne_iff_ne.mpr h0, beq_iff_eq, h0]
      refine ⟨(ok2, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq, bind_ok, hi1, bind_ok]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, ok2]
        rw [hi1_val]
        conv_rhs => unfold msgImpliesObsOk
        simp only [hlt, ↓reduceDIte, Bool.and_assoc]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold msgImpliesObsOk
      simp [hlt]
  · exact hi

theorem check_guest_rules_loop_eq (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (is_guest is_gateway : Std.U64) (obs msg : Array Std.U64 64#usize)
    (gw_target : Array Std.U8 64#usize) (revoked : Std.U64)
    (count : Std.Usize) (ok1 : Bool) (i : Std.Usize)
    (hsc : seat_count.val ≤ 64) (hcnt : count.val = seat_count.val) (hi : i.val ≤ count.val) :
    supervision.check_guest_rules_loop seat_count sup is_guest is_gateway obs msg gw_target
      revoked count ok1 i =
      ok (ok1 && guestRulesOk seat_count sup is_guest is_gateway obs msg gw_target revoked
        count.val i.val) := by
  let inv : (Bool × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ count.val
  let measure : (Bool × Std.Usize) → Nat := fun (_, idx) => count.val - idx.val
  let spec : (Bool × Std.Usize) → Bool :=
    fun (b, idx) => b && guestRulesOk seat_count sup is_guest is_gateway obs msg gw_target
      revoked count.val idx.val
  unfold supervision.check_guest_rules_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, idx⟩ hidx
    unfold supervision.check_guest_rules_loop.body
    by_cases hlt : idx.val < count.val
    · left
      have hlt' : idx < count := UScalar.lt_imp _ _ hlt
      have hidx64 : idx.val < (64#usize).val := by simp; omega
      have hseat : UScalar.cast .U8 idx = pack idx.val := cast_usize_u8_eq_pack idx (by omega)
      have hseat_val : (UScalar.cast .U8 idx).val = idx.val := by rw [hseat, pack_u8_val (by omega)]
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, lift_eq_ok, bind_ok,
        array_index_usize_ok sup idx hidx64, has_bit_eq]
      set s := arrGet sup idx.val
      let supOk : Bool := if s != types.NO_SEAT then !bitAt is_guest s.val else true
      have hok2 :
          (if s != types.NO_SEAT then
            if bitAt is_guest s.val then ok false else ok b
           else ok b) = ok (b && supOk) := by
        dsimp only [supOk]
        cases hne : (s != types.NO_SEAT)
        · simp
        · cases bitAt is_guest s.val <;> simp
      rw [hok2, bind_ok, hseat_val]
      let stepBool := guestRuleAtBool seat_count sup is_guest is_gateway obs msg gw_target revoked idx.val
      have hok3 :
          (if bitAt is_guest idx.val then do
            let gw ← Array.index_usize gw_target idx
            let gw_bit ← types.bit_of gw
            if bitAt revoked idx.val then do
              let i5 ← Array.index_usize obs idx
              if (i5 &&& ~~~gw_bit) != 0#u64 then ok false
              else do
                let i8 ← Array.index_usize msg idx
                if (i8 &&& ~~~gw_bit) != 0#u64 then ok false else ok (b && supOk)
            else
              if gw >= seat_count then ok false
              else if gw = UScalar.cast .U8 idx then ok false
              else if bitAt is_gateway gw.val then
                if bitAt revoked gw.val then ok false
                else do
                  let i5 ← Array.index_usize obs idx
                  if i5 != gw_bit then ok false
                  else do
                    let i6 ← Array.index_usize msg idx
                    if i6 != gw_bit then ok false else ok (b && supOk)
              else ok false
          else do
            let i5 ← Array.index_usize gw_target idx
            if i5 != types.NO_SEAT then ok false else ok (b && supOk)) =
          ok (b && stepBool) := by
        dsimp only [stepBool, guestRuleAtBool]
        change _ = ok (b && (supOk && _))
        cases hgu : bitAt is_guest idx.val
        · simp only [Bool.false_eq_true, ↓reduceIte, array_index_usize_ok gw_target idx hidx64,
            bind_ok]
          by_cases hgwNo : arrGet gw_target idx.val = types.NO_SEAT
          · simp [hgwNo]
          · simp [bne_iff_ne.mpr hgwNo, hgwNo]
        · simp only [↓reduceIte, array_index_usize_ok gw_target idx hidx64, bind_ok,
            bit_of_eq]
          set gw := arrGet gw_target idx.val
          set gwBit := bitOfMask gw.val
          cases hrev : bitAt revoked idx.val
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hgwGe : gw.val ≥ seat_count.val
            · have h1 : gw ≥ seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hgwGe
              have hltf : ¬ gw.val < seat_count.val := by omega
              simp [h1, hltf]
            · have h1 : ¬ (gw ≥ seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hgwGe
              have hltt : gw.val < seat_count.val := by omega
              simp only [h1, hltt, decide_true, Bool.true_and, ↓reduceIte]
              by_cases hgwSelf : gw = pack idx.val
              · simp [hseat, hgwSelf]
              · simp only [hseat, hgwSelf, ↓reduceIte, bne_iff_ne.mpr hgwSelf, Bool.true_and]
                cases hgwIs : bitAt is_gateway gw.val
                · simp
                · simp only [↓reduceIte, Bool.true_and]
                  cases hgwRev : bitAt revoked gw.val
                  · simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte,
                      array_index_usize_ok obs idx hidx64, bind_ok]
                    by_cases hobsEq : arrGet obs idx.val = gwBit
                    · simp only [hobsEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                        beq_self_eq_true, Bool.true_and, array_index_usize_ok msg idx hidx64,
                        bind_ok]
                      by_cases hmsgEq : arrGet msg idx.val = gwBit
                      · simp [hmsgEq]
                      · simp [bne_iff_ne.mpr hmsgEq, hmsgEq]
                    · simp [bne_iff_ne.mpr hobsEq, beq_iff_eq, hobsEq]
                  · simp
          · simp only [↓reduceIte, array_index_usize_ok obs idx hidx64, bind_ok]
            by_cases h1 : (arrGet obs idx.val &&& ~~~gwBit) = 0#u64
            · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true, Bool.true_and, array_index_usize_ok msg idx hidx64,
                bind_ok]
              by_cases h2 : (arrGet msg idx.val &&& ~~~gwBit) = 0#u64
              · simp [h2]
              · simp [bne_iff_ne.mpr h2, h2]
            · simp [bne_iff_ne.mpr h1, beq_iff_eq, h1]
      refine ⟨(b && stepBool, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · rw [hok3, bind_ok, hi1, bind_ok]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, stepBool]
        rw [hi1_val]
        conv_rhs => unfold guestRulesOk
        simp only [hlt, ↓reduceDIte, Bool.and_assoc]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold guestRulesOk
      simp [hlt]
  · exact hi

theorem check_supervisor_auth_loop_eq (sup : Array Std.U8 64#usize) (is_guest : Std.U64)
    (obs msg : Array Std.U64 64#usize) (revoked : Std.U64)
    (count : Std.Usize) (ok1 : Bool) (i : Std.Usize)
    (hcnt : count.val ≤ 64) (hi : i.val ≤ count.val) :
    supervision.check_supervisor_auth_loop sup is_guest obs msg revoked count ok1 i =
      ok (ok1 && supAuthOk sup is_guest obs msg revoked count.val i.val) := by
  let inv : (Bool × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ count.val
  let measure : (Bool × Std.Usize) → Nat := fun (_, idx) => count.val - idx.val
  let spec : (Bool × Std.Usize) → Bool :=
    fun (b, idx) => b && supAuthOk sup is_guest obs msg revoked count.val idx.val
  unfold supervision.check_supervisor_auth_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, idx⟩ hidx
    unfold supervision.check_supervisor_auth_loop.body
    by_cases hlt : idx.val < count.val
    · left
      have hlt' : idx < count := UScalar.lt_imp _ _ hlt
      have hidx64 : idx.val < (64#usize).val := by simp; omega
      have hseat : UScalar.cast .U8 idx = pack idx.val := cast_usize_u8_eq_pack idx (by omega)
      have hseat_val : (UScalar.cast .U8 idx).val = idx.val := by rw [hseat, pack_u8_val (by omega)]
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, lift_eq_ok, bind_ok, has_bit_eq, hseat_val]
      let stepBool := supAuthAtBool sup is_guest obs msg revoked idx.val
      have hok2 :
          (if bitAt revoked idx.val then ok b
           else
             if bitAt is_guest idx.val then ok b
             else do
               let p ← Array.index_usize sup idx
               if p != types.NO_SEAT then
                 if bitAt revoked p.val then ok false
                 else do
                   let i3 ← Array.index_usize obs idx
                   if bitAt i3 p.val then do
                     let i4 ← Array.index_usize msg idx
                     if bitAt i4 p.val then ok b else ok false
                   else ok false
               else ok b) = ok (b && stepBool) := by
        dsimp only [stepBool, supAuthAtBool]
        cases hrev : bitAt revoked idx.val
        · simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
          cases hgu : bitAt is_guest idx.val
          · simp only [Bool.false_eq_true, ↓reduceIte, array_index_usize_ok sup idx hidx64,
              bind_ok]
            set p := arrGet sup idx.val
            cases hne : (p != types.NO_SEAT)
            · simp
            · simp only [↓reduceIte]
              cases hpr : bitAt revoked p.val
              · simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte,
                  array_index_usize_ok obs idx hidx64, bind_ok]
                cases hpo : bitAt (arrGet obs idx.val) p.val
                · simp
                · simp only [Bool.true_and, ↓reduceIte,
                    array_index_usize_ok msg idx hidx64, bind_ok]
                  cases bitAt (arrGet msg idx.val) p.val <;> simp
              · simp
          · simp
        · simp
      refine ⟨(b && stepBool, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · rw [hok2, bind_ok, hi1, bind_ok]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, stepBool]
        rw [hi1_val]
        conv_rhs => unfold supAuthOk
        simp only [hlt, ↓reduceDIte, Bool.and_assoc]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold supAuthOk
      simp [hlt]
  · exact hi

theorem validate_policy_eq (g : types.PolicyGraph) :
    supervision.validate_policy g = liftResult id (validatePolicySpec g) := by
  unfold supervision.validate_policy validatePolicySpec
  by_cases h0 : g.seat_count.val = 0
  · have heq : g.seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : g.seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : g.seat_count.val > 64
    · have hgt' : g.seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (g.seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
      simp only [hgt', hor, ↓reduceIte, valid_seat_mask_eq, lift_eq_ok, bind_ok]
      set invalid := ~~~validSeatMask g.seat_count.val
      by_cases hg1 : (g.is_guest &&& invalid) ≠ 0#u64
      · simp [bne_iff_ne.mpr hg1, hg1, liftResult]
      · simp only [not_not] at hg1
        simp only [hg1, bne_self_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
          false_or, ↓reduceIte]
        by_cases hg2 : (g.is_gateway &&& invalid) ≠ 0#u64
        · simp [bne_iff_ne.mpr hg2, hg2, liftResult]
        · simp only [not_not] at hg2
          simp only [hg2, bne_self_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
            false_or, ↓reduceIte]
          by_cases hg3 : (g.revoked_mask &&& invalid) ≠ 0#u64
          · simp [bne_iff_ne.mpr hg3, hg3, liftResult]
          · simp only [not_not] at hg3
            simp only [hg3, bne_self_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
              ↓reduceIte]
            have hgb : supervision.check_grant_bounds g (validSeatMask g.seat_count.val) =
                ok (if grantBoundsOk g.observe_grants g.message_grants invalid g.seat_count.val 0
                    then .Ok () else .Err .PolicyCorrupt) := by
              unfold supervision.check_grant_bounds
              simp only [hne, hgt', ↓reduceIte, lift_eq_ok, bind_ok]
              rw [check_grant_bounds_loop_eq g.observe_grants g.message_grants invalid _ true 0#usize
                (by rw [U8.cast_Usize_val_eq]; omega) (by simp)]
              simp only [U8.cast_Usize_val_eq, zero_usize_val, Bool.true_and, bind_ok]
              cases grantBoundsOk g.observe_grants g.message_grants invalid g.seat_count.val 0 <;> rfl
            rw [hgb, bind_ok]
            cases hgbv : grantBoundsOk g.observe_grants g.message_grants invalid g.seat_count.val 0
            · simp [liftResult]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, try_branch_ok, bind_ok,
                validate_supervision_eq]
              cases hsup : validateSupervisionSpec g.seat_count g.supervisors with
              | error e => simp [liftResult]
              | ok u =>
                cases u
                simp only [liftResult, id_eq, bind_ok, try_branch_ok]
                have hmo : supervision.check_message_implies_observe g =
                    ok (if msgImpliesObsOk g.observe_grants g.message_grants g.seat_count.val 0
                        then .Ok () else .Err .MessageWithoutObserve) := by
                  unfold supervision.check_message_implies_observe
                  simp only [hne, hgt', ↓reduceIte, lift_eq_ok, bind_ok]
                  rw [check_message_implies_observe_loop_eq g.observe_grants g.message_grants _ true 0#usize
                    (by rw [U8.cast_Usize_val_eq]; omega) (by simp)]
                  simp only [U8.cast_Usize_val_eq, zero_usize_val, Bool.true_and, bind_ok]
                  cases msgImpliesObsOk g.observe_grants g.message_grants g.seat_count.val 0 <;> rfl
                rw [hmo, bind_ok]
                cases hmov : msgImpliesObsOk g.observe_grants g.message_grants g.seat_count.val 0
                · simp [liftResult]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, try_branch_ok, bind_ok]
                  have hgr : supervision.check_guest_rules g =
                      ok (if (g.is_guest &&& g.is_gateway) ≠ 0#u64 ∨
                          !guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
                            g.observe_grants g.message_grants g.gateway_target g.revoked_mask
                            g.seat_count.val 0
                          then .Err .GuestDirectGrantForbidden else .Ok ()) := by
                    unfold supervision.check_guest_rules
                    simp only [hne, hgt', ↓reduceIte, lift_eq_ok, bind_ok]
                    by_cases hgg : (g.is_guest &&& g.is_gateway) ≠ 0#u64
                    · simp [bne_iff_ne.mpr hgg, hgg]
                    · simp only [not_not] at hgg
                      simp only [hgg, bne_self_eq_false, Bool.false_eq_true, ne_eq,
                        not_true_eq_false, false_or, ↓reduceIte]
                      rw [check_guest_rules_loop_eq g.seat_count g.supervisors g.is_guest g.is_gateway
                        g.observe_grants g.message_grants g.gateway_target g.revoked_mask _ true 0#usize
                        (by omega) (U8.cast_Usize_val_eq g.seat_count) (by simp)]
                      simp only [U8.cast_Usize_val_eq, zero_usize_val, Bool.true_and, bind_ok]
                      cases guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
                        g.observe_grants g.message_grants g.gateway_target g.revoked_mask
                        g.seat_count.val 0 <;> simp
                  rw [hgr, bind_ok]
                  by_cases hgg : (g.is_guest &&& g.is_gateway) = 0#u64
                  · cases guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
                        g.observe_grants g.message_grants g.gateway_target g.revoked_mask
                        g.seat_count.val 0
                    · simp [hgg, liftResult]
                    · simp only [hgg, ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true,
                        or_self, ↓reduceIte, try_branch_ok, bind_ok]
                      have hsa : supervision.check_supervisor_auth g =
                          ok (if supAuthOk g.supervisors g.is_guest g.observe_grants g.message_grants
                              g.revoked_mask g.seat_count.val 0
                              then .Ok () else .Err .SupervisorNotAuthorized) := by
                        unfold supervision.check_supervisor_auth
                        simp only [hne, hgt', ↓reduceIte, lift_eq_ok, bind_ok]
                        rw [check_supervisor_auth_loop_eq g.supervisors g.is_guest g.observe_grants
                          g.message_grants g.revoked_mask _ true 0#usize
                          (by rw [U8.cast_Usize_val_eq]; omega) (by simp)]
                        simp only [U8.cast_Usize_val_eq, zero_usize_val, Bool.true_and, bind_ok]
                        cases supAuthOk g.supervisors g.is_guest g.observe_grants g.message_grants
                          g.revoked_mask g.seat_count.val 0 <;> rfl
                      rw [hsa, bind_ok]
                      cases supAuthOk g.supervisors g.is_guest g.observe_grants g.message_grants
                          g.revoked_mask g.seat_count.val 0 <;> simp [liftResult]
                  · simp [hgg, liftResult]

theorem walk_escalation_chain_loop_eq (g : types.PolicyGraph)
    (hops : Array Std.U8 64#usize) (cur len status step : Std.U8)
    (hsc : g.seat_count.val ≤ 64) (hcur : cur.val < g.seat_count.val)
    (hstep : step.val ≤ g.seat_count.val) (hlen : len.val ≤ step.val) :
    supervision.walk_escalation_chain_loop g.seat_count g.supervisors g.is_guest
      g.observe_grants g.message_grants g.revoked_mask hops cur len status step =
      ok (walkEscSpec g hops cur len status step.val) := by
  let inv : (Array Std.U8 64#usize × Std.U8 × Std.U8 × Std.U8 × Std.U8) → Prop :=
    fun (_, c, l, _, st) => c.val < g.seat_count.val ∧ st.val ≤ g.seat_count.val ∧ l.val ≤ st.val
  let measure : (Array Std.U8 64#usize × Std.U8 × Std.U8 × Std.U8 × Std.U8) → Nat :=
    fun (_, _, _, _, st) => g.seat_count.val - st.val
  let spec : (Array Std.U8 64#usize × Std.U8 × Std.U8 × Std.U8 × Std.U8) →
      (Array Std.U8 64#usize × Std.U8 × Std.U8) :=
    fun (hp, c, l, s, st) => walkEscSpec g hp c l s st.val
  unfold supervision.walk_escalation_chain_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨hp, c, l, s, st⟩ ⟨hc_lt, hst_le, hl_le⟩
    unfold supervision.walk_escalation_chain_loop.body
    by_cases hlt : st.val < g.seat_count.val
    · left
      have hlt' : st < g.seat_count := UScalar.lt_imp _ _ hlt
      have hst1 : st + 1#u8 = ok (pack (st.val + 1)) := u8_add_one_eq st (by omega)
      have hst1_val : (pack (ty := .U8) (st.val + 1)).val = st.val + 1 := pack_u8_val (by omega)
      simp only [hlt', ↓reduceIte]
      by_cases hs0 : s = 0#u8
      · have hlenIdx : (UScalar.cast .Usize l).val < (64#usize).val := by
          simp [U8.cast_Usize_val_eq]; omega
        have hcIdx : (UScalar.cast .Usize c).val < (64#usize).val := by
          simp [U8.cast_Usize_val_eq]; omega
        have hl1 : l + 1#u8 = ok (pack (l.val + 1)) := u8_add_one_eq l (by omega)
        have hl1_val : (pack (ty := .U8) (l.val + 1)).val = l.val + 1 := pack_u8_val (by omega)
        simp only [hs0, ↓reduceIte, lift_eq_ok, bind_ok,
          array_update_ok hp _ c hlenIdx, hl1,
          array_index_usize_ok g.supervisors _ hcIdx, U8.cast_Usize_val_eq]
        set hp1 := hp.set (UScalar.cast .Usize l) c
        set p := arrGet g.supervisors c.val
        by_cases hpNo : p = types.NO_SEAT
        · refine ⟨(hp1, c, pack (l.val + 1), 1#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [hpNo, hst1]
          · exact ⟨hc_lt, by omega, by omega⟩
          · dsimp only [measure]; omega
          · dsimp only [spec]
            rw [hst1_val]
            conv_rhs => unfold walkEscSpec
            simp [hlt, hs0, hpNo, hp1, p]
        · simp only [hpNo, ↓reduceIte]
          by_cases hpGe : p.val ≥ g.seat_count.val
          · have hpGe' : p ≥ g.seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hpGe
            refine ⟨(hp1, c, pack (l.val + 1), 2#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp [hpGe', hst1]
            · exact ⟨hc_lt, by omega, by omega⟩
            · dsimp only [measure]; omega
            · dsimp only [spec]
              rw [hst1_val]
              conv_rhs => unfold walkEscSpec
              simp [hlt, hs0, hpNo, hpGe, hp1, p]
          · have hpGe' : ¬ (p ≥ g.seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hpGe
            simp only [hpGe', ↓reduceIte]
            by_cases hpSelf : p = c
            · refine ⟨(hp1, c, pack (l.val + 1), 3#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
              · simp [hpSelf, hst1]
              · exact ⟨hc_lt, by omega, by omega⟩
              · dsimp only [measure]; omega
              · dsimp only [spec]
                rw [hst1_val]
                conv_rhs => unfold walkEscSpec
                have hcNo : c ≠ types.NO_SEAT := hpSelf ▸ hpNo
                have hcGe : ¬ (c.val ≥ g.seat_count.val) := by omega
                simp [hlt, hcNo, hcGe, hpSelf, hp1, p]
            · simp only [hpSelf, ↓reduceIte, has_bit_eq, bind_ok]
              cases hpg : bitAt g.is_guest p.val
              · simp only [Bool.false_eq_true, ↓reduceIte, has_bit_eq, bind_ok]
                cases hpr : bitAt g.revoked_mask p.val
                · simp only [Bool.false_eq_true, ↓reduceIte,
                    array_index_usize_ok g.observe_grants _ hcIdx, U8.cast_Usize_val_eq,
                    bind_ok, has_bit_eq]
                  cases hpo : bitAt (arrGet g.observe_grants c.val) p.val
                  · refine ⟨(hp1, c, pack (l.val + 1), 5#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
                    · simp [hst1]
                    · exact ⟨hc_lt, by omega, by omega⟩
                    · dsimp only [measure]; omega
                    · dsimp only [spec]
                      rw [hst1_val]
                      conv_rhs => unfold walkEscSpec
                      simp [hlt, hs0, hpNo, hpGe, hpSelf, hpg, hpr, hpo, hp1, p]
                  · simp only [↓reduceIte, array_index_usize_ok g.message_grants _ hcIdx,
                      U8.cast_Usize_val_eq, bind_ok, has_bit_eq]
                    cases hpm : bitAt (arrGet g.message_grants c.val) p.val
                    · refine ⟨(hp1, c, pack (l.val + 1), 5#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
                      · simp [hst1]
                      · exact ⟨hc_lt, by omega, by omega⟩
                      · dsimp only [measure]; omega
                      · dsimp only [spec]
                        rw [hst1_val]
                        conv_rhs => unfold walkEscSpec
                        simp [hlt, hs0, hpNo, hpGe, hpSelf, hpg, hpr, hpo, hpm, hp1, p]
                    · refine ⟨(hp1, p, pack (l.val + 1), 0#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
                      · simp [hst1]
                      · exact ⟨by omega, by omega, by omega⟩
                      · dsimp only [measure]; omega
                      · dsimp only [spec]
                        rw [hst1_val]
                        conv_rhs => unfold walkEscSpec
                        simp [hlt, hs0, hpNo, hpGe, hpSelf, hpg, hpr, hpo, hpm, hp1, p]
                · refine ⟨(hp1, c, pack (l.val + 1), 5#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
                  · simp [hst1]
                  · exact ⟨hc_lt, by omega, by omega⟩
                  · dsimp only [measure]; omega
                  · dsimp only [spec]
                    rw [hst1_val]
                    conv_rhs => unfold walkEscSpec
                    simp [hlt, hs0, hpNo, hpGe, hpSelf, hpg, hpr, hp1, p]
              · refine ⟨(hp1, c, pack (l.val + 1), 4#u8, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
                · simp [hst1]
                · exact ⟨hc_lt, by omega, by omega⟩
                · dsimp only [measure]; omega
                · dsimp only [spec]
                  rw [hst1_val]
                  conv_rhs => unfold walkEscSpec
                  simp [hlt, hs0, hpNo, hpGe, hpSelf, hpg, hp1, p]
      · refine ⟨(hp, c, l, s, pack (st.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hs0, hst1]
        · exact ⟨hc_lt, by omega, by omega⟩
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hst1_val]
          conv_rhs => unfold walkEscSpec
          simp [hlt, hs0]
    · right
      have hlt' : ¬ (st < g.seat_count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold walkEscSpec
      simp [hlt]
  · exact ⟨hcur, hstep, hlen⟩

theorem walk_escalation_chain_eq (g : types.PolicyGraph) (caller : Std.U8) :
    supervision.walk_escalation_chain g caller = liftResult id (walkEscVerdict g caller) := by
  unfold supervision.walk_escalation_chain walkEscVerdict
  by_cases h0 : g.seat_count.val = 0
  · have heq : g.seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [heq, h0, liftResult]
  · have hne : g.seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hne, ↓reduceIte]
    by_cases hgt : g.seat_count.val > 64
    · have hgt' : g.seat_count > types.MAX_SEATS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (g.seat_count > types.MAX_SEATS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_seats_u8_val]; exact hgt
      have hor : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
      simp only [hgt', hor, ↓reduceIte]
      by_cases hcu : caller.val ≥ g.seat_count.val
      · have hcu' : caller ≥ g.seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hcu
        simp [hcu', hcu, liftResult]
      · have hcu' : ¬ (caller ≥ g.seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hcu
        simp only [hcu', hcu, ↓reduceIte]
        rw [walk_escalation_chain_loop_eq g _ caller 0#u8 0#u8 0#u8
          (by omega) (by omega) (by simp) (by simp)]
        simp only [bind_ok]
        have h0u8 : (0#u8).val = 0 := rfl
        rw [h0u8]
        rcases walkEscSpec g (Array.repeat 64#usize types.NO_SEAT) caller 0#u8 0#u8 0 with ⟨hops1, len, status⟩
        dsimp only
        split_ifs <;> simp_all [liftResult]

theorem escalation_chain_eq (g : types.PolicyGraph) (caller : Std.U8) :
    supervision.escalation_chain g caller = liftResult id (escalationChainSpec g caller) := by
  unfold supervision.escalation_chain escalationChainSpec
  rw [check_caller_eq]
  cases hc : checkCallerSpec g caller with
  | error e => simp [liftResult]
  | ok u =>
    cases u
    have hact : ActiveSeat g caller.val := (checkCallerSpec_ok_iff g caller).mp hc
    have hidx : (UScalar.cast .Usize caller).val < (64#usize).val := by
      obtain ⟨_, hsc64, hcal_lt, _⟩ := hact
      simp [U8.cast_Usize_val_eq]; omega
    simp only [liftResult, id_eq, bind_ok, try_branch_ok, lift_eq_ok, has_bit_eq]
    cases hguest : bitAt g.is_guest caller.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact walk_escalation_chain_eq g caller
    · simp only [↓reduceIte, array_index_usize_ok g.gateway_target _ hidx,
        U8.cast_Usize_val_eq, bind_ok]
      set gw := arrGet g.gateway_target caller.val
      by_cases h1 : gw.val < g.seat_count.val
      · have h1' : gw < g.seat_count := UScalar.lt_imp _ _ h1
        simp only [h1', h1, true_and, ↓reduceIte]
        by_cases h2 : gw ≠ caller
        · simp only [bne_iff_ne.mpr h2, eq_true h2, true_and, ↓reduceIte]
          cases h3 : bitAt g.is_gateway gw.val
          · simp
          · simp only [↓reduceIte, true_and]
            cases h4 : bitAt g.revoked_mask gw.val
            · simp only [Bool.false_eq_true, ↓reduceIte, true_and,
                array_index_usize_ok g.observe_grants _ hidx, U8.cast_Usize_val_eq,
                bind_ok]
              cases h5 : bitAt (arrGet g.observe_grants caller.val) gw.val
              · simp
              · simp only [↓reduceIte, true_and,
                  array_index_usize_ok g.message_grants _ hidx, U8.cast_Usize_val_eq,
                  bind_ok]
                cases h6 : bitAt (arrGet g.message_grants caller.val) gw.val
                · simp
                · simp only [↓reduceIte]
                  rw [array_update_ok _ 0#usize caller (by simp), bind_ok,
                    array_update_ok _ 1#usize gw (by simp), bind_ok]
            · simp
        · have heqc : gw = caller := Classical.not_not.mp h2
          simp [heqc]
      · have h1' : ¬ (gw < g.seat_count) := by rw [UScalar.lt_equiv]; exact h1
        simp [h1', h1]

/-! ## FSPEC-003 Label Validation & Guide Rendering Refinement -/

theorem is_label_first_byte_eq (b : Std.U8) :
    render.is_label_first_byte b = ok (isLabelFirstByte b.val) := by
  unfold render.is_label_first_byte isLabelFirstByte
  by_cases h1 : 97 ≤ b.val <;> by_cases h2 : b.val ≤ 122 <;>
    by_cases h3 : 48 ≤ b.val <;> by_cases h4 : b.val ≤ 57 <;>
    simp [ge_iff_le, UScalar.le_equiv, h1, h2, h3, h4]

theorem is_label_byte_eq (b : Std.U8) :
    render.is_label_byte b = ok (isLabelByte b.val) := by
  unfold render.is_label_byte isLabelByte
  by_cases h1 : 97 ≤ b.val
  · by_cases h2 : b.val ≤ 122
    · simp [ge_iff_le, UScalar.le_equiv, h1, h2]
    · have h3 : 48 ≤ b.val := by omega
      have h4 : ¬ b.val ≤ 57 := by omega
      have h5 : b.val ≠ 46 := by omega
      have h6 : b.val ≠ 95 := by omega
      have h7 : b.val ≠ 45 := by omega
      simp [ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, h1, h2, h3, h4, h5, h6, h7]
  · by_cases h3 : 48 ≤ b.val
    · by_cases h4 : b.val ≤ 57
      · simp [ge_iff_le, UScalar.le_equiv, h1, h3, h4]
      · have h5 : b.val ≠ 46 := by omega
        have h7 : b.val ≠ 45 := by omega
        by_cases h6 : b.val = 95 <;>
          simp [ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, h1, h3, h4, h5, h6, h7]
    · have h6 : b.val ≠ 95 := by omega
      by_cases h5 : b.val = 46 <;> by_cases h7 : b.val = 45 <;>
        simp [ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, h1, h3, h5, h6, h7]

theorem validate_label_loop_eq (a : Array Std.U8 64#usize) (len : Std.Usize)
    (ok1 prevDot : Bool) (i : Std.Usize)
    (hlen : len.val ≤ 64) (hi : i.val ≤ len.val) :
    render.validate_label_loop a len ok1 prevDot i =
      ok (ok1 && labelSliceOk a len.val i.val prevDot) := by
  let inv : (Bool × Bool × Std.Usize) → Prop := fun (_, _, idx) => idx.val ≤ len.val
  let measure : (Bool × Bool × Std.Usize) → Nat := fun (_, _, idx) => len.val - idx.val
  let spec : (Bool × Bool × Std.Usize) → Bool :=
    fun (b, pd, idx) => b && labelSliceOk a len.val idx.val pd
  unfold render.validate_label_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, pd, idx⟩ hidx
    unfold render.validate_label_loop.body
    by_cases hlt : idx.val < len.val
    · left
      have hlt' : idx < len := UScalar.lt_imp _ _ hlt
      have hidx64 : idx.val < (64#usize).val := by simp; omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, array_index_usize_ok a idx hidx64, bind_ok,
        is_label_byte_eq]
      set ch := arrGet a idx.val
      have hchEq : (ch = 46#u8) ↔ ch.val = 46 := by simpa using UScalar.eq_equiv ch 46#u8
      let stepOk : Bool := isLabelByte ch.val && !(pd && decide (ch.val = 46))
      let ok3 : Bool := b && stepOk
      have hstep :
          (do
            let ok2 ← if isLabelByte ch.val then ok b else ok false
            let ok3' ← if pd then if ch = 46#u8 then ok false else ok ok2 else ok ok2
            let i1 ← idx + 1#usize
            ok (cont (β := Bool) (ok3', decide (ch = 46#u8), i1))) =
          ok (cont (β := Bool) (ok3, decide (ch.val = 46), pack (idx.val + 1))) := by
        have hdec : decide (ch = 46#u8) = decide (ch.val = 46) := by
          simp [hchEq]
        rw [hdec, hi1]
        dsimp only [ok3, stepOk]
        cases isLabelByte ch.val <;> cases pd <;> by_cases h46 : ch.val = 46 <;>
          simp [hchEq, h46]
      refine ⟨(ok3, decide (ch.val = 46), pack (idx.val + 1)), hstep, ?_, ?_, ?_⟩
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, ok3, stepOk]
        rw [hi1_val]
        conv_rhs => unfold labelSliceOk
        simp only [hlt, ↓reduceDIte, Bool.and_assoc, ch]
    · right
      have hlt' : ¬ (idx < len) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold labelSliceOk
      simp [hlt]
  · exact hi

theorem validate_label_eq (label : types.LabelBuf) :
    render.validate_label label = liftResult id (validateLabelSpec label) := by
  unfold render.validate_label validateLabelSpec validateLabelBool
  simp only [lift_eq_ok, bind_ok]
  by_cases h0 : label.len.val = 0
  · have hcast0 : UScalar.cast .Usize label.len = 0#usize :=
      UScalar.eq_of_val_eq (by rw [U8.cast_Usize_val_eq]; exact h0)
    simp [hcast0, h0, liftResult]
  · have hcastNe : UScalar.cast .Usize label.len ≠ 0#usize := by
      intro h; have := UScalar.val_eq_of_eq h; rw [U8.cast_Usize_val_eq] at this; exact h0 this
    simp only [hcastNe, ↓reduceIte]
    by_cases hgt : label.len.val > 64
    · have hgt' : UScalar.cast .Usize label.len > types.MAX_LABEL_BYTES := by
        rw [gt_iff_lt, UScalar.lt_equiv, U8.cast_Usize_val_eq, max_label_bytes_val]; exact hgt
      have hleF : ¬ label.len.val ≤ 64 := by omega
      simp [hgt', hleF, liftResult]
    · have hgt' : ¬ (UScalar.cast .Usize label.len > types.MAX_LABEL_BYTES) := by
        rw [gt_iff_lt, UScalar.lt_equiv, U8.cast_Usize_val_eq, max_label_bytes_val]; exact hgt
      have h1 : 1 ≤ label.len.val := by omega
      have h64 : label.len.val ≤ 64 := by omega
      simp only [hgt', h1, h64, decide_true, Bool.true_and, ↓reduceIte]
      rw [array_index_usize_ok label.bytes 0#usize (by simp), zero_usize_val, bind_ok,
        is_label_first_byte_eq, bind_ok]
      cases hf : isLabelFirstByte (arrGet label.bytes 0).val
      · simp [liftResult]
      · simp only [Bool.true_and, ↓reduceIte]
        rw [validate_label_loop_eq label.bytes _ true false 0#usize
          (by rw [U8.cast_Usize_val_eq]; exact h64) (by simp)]
        simp only [U8.cast_Usize_val_eq, zero_usize_val, Bool.true_and, bind_ok]
        cases labelSliceOk label.bytes label.len.val 0 false <;> simp [liftResult]

theorem validate_peer_labels_loop_eq (peerLabels : Array types.LabelBuf 6#usize)
    (limit : Std.Usize) (ok1 : Bool) (i : Std.Usize)
    (hlim : limit.val ≤ 6) (hi : i.val ≤ limit.val) :
    render.validate_peer_labels_loop peerLabels limit ok1 i =
      ok (ok1 && peerLabelsOk peerLabels limit.val i.val) := by
  let inv : (Bool × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ limit.val
  let measure : (Bool × Std.Usize) → Nat := fun (_, idx) => limit.val - idx.val
  let spec : (Bool × Std.Usize) → Bool :=
    fun (b, idx) => b && peerLabelsOk peerLabels limit.val idx.val
  unfold render.validate_peer_labels_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, idx⟩ hidx
    unfold render.validate_peer_labels_loop.body
    by_cases hlt : idx.val < limit.val
    · left
      have hlt' : idx < limit := UScalar.lt_imp _ _ hlt
      have hidx6 : idx.val < (6#usize).val := by simp; omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, array_index_usize_ok peerLabels idx hidx6, bind_ok,
        validate_label_eq]
      set lb := arrGet peerLabels idx.val
      cases hv : validateLabelBool lb
      · refine ⟨(false, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [validateLabelSpec, hv, liftResult, hi1]
        · dsimp only [inv]; omega
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hi1_val]
          conv_rhs => unfold peerLabelsOk
          simp [hlt, lb, hv]
      · refine ⟨(b, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [validateLabelSpec, hv, liftResult, hi1]
        · dsimp only [inv]; omega
        · dsimp only [measure]; omega
        · dsimp only [spec]
          rw [hi1_val]
          conv_rhs => unfold peerLabelsOk
          simp [hlt, lb, hv]
    · right
      have hlt' : ¬ (idx < limit) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold peerLabelsOk
      simp [hlt]
  · exact hi

theorem validate_peer_labels_eq (peerLabels : Array types.LabelBuf 6#usize) (count : Std.U8) :
    render.validate_peer_labels peerLabels count =
      liftResult id (validatePeerLabelsSpec peerLabels count) := by
  unfold render.validate_peer_labels validatePeerLabelsSpec
  by_cases hgt : count.val > 6
  · have hgt' : count > types.MAX_GUIDE_PEERS_U8 := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]; exact hgt
    simp [hgt', hgt, liftResult]
  · have hgt' : ¬ (count > types.MAX_GUIDE_PEERS_U8) := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]; exact hgt
    simp only [hgt', hgt, ↓reduceIte, lift_eq_ok, bind_ok]
    rw [validate_peer_labels_loop_eq peerLabels _ true 0#usize
      (by rw [U8.cast_Usize_val_eq]; omega) (by simp)]
    simp only [U8.cast_Usize_val_eq, zero_usize_val, Bool.true_and, bind_ok]
    cases peerLabelsOk peerLabels count.val 0 <;> simp [liftResult]

theorem push_byte_eq (dst : types.RenderedGuide) (b : Std.U8) :
    render.push_byte dst b = ok (pushByteSpec dst b) := by
  unfold render.push_byte pushByteSpec
  simp only [lift_eq_ok, bind_ok]
  by_cases hlt : dst.len.val < 1024
  · have hlt' : UScalar.cast .Usize dst.len < types.MAX_GUIDE_BYTES := by
      rw [UScalar.lt_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hlt
    have hidx : (UScalar.cast .Usize dst.len).val < (1024#usize).val := by
      simp [U16.cast_Usize_val_eq]; exact hlt
    have hadd : dst.len + 1#u16 = ok (pack (dst.len.val + 1)) := u16_add_one_eq dst.len (by omega)
    simp only [hlt', hlt, ↓reduceIte, array_update_ok dst.buf _ b hidx, hadd, bind_ok]
  · have hlt' : ¬ (UScalar.cast .Usize dst.len < types.MAX_GUIDE_BYTES) := by
      rw [UScalar.lt_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hlt
    simp [hlt', hlt]

theorem push_header_loop_eq (a : Array Std.U8 1024#usize) (start i : Std.Usize)
    (hfit : start.val + 22 ≤ 1024) (hi : i.val ≤ 22) :
    render.push_header_loop a start i = ok (copyFromList a start.val headerBytesList i.val) := by
  let inv : (Array Std.U8 1024#usize × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ 22
  let measure : (Array Std.U8 1024#usize × Std.Usize) → Nat := fun (_, idx) => 22 - idx.val
  let spec : (Array Std.U8 1024#usize × Std.Usize) → Array Std.U8 1024#usize :=
    fun (arr, idx) => copyFromList arr start.val headerBytesList idx.val
  have h22 : headerBytesList.length = 22 := by decide
  unfold render.push_header_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨arr, idx⟩ hidx
    unfold render.push_header_loop.body
    by_cases hlt : idx.val < 22
    · left
      have hlt' : idx < 22#usize := UScalar.lt_imp _ _ hlt
      have hsrc : Array.index_usize render.HEADER_BYTES idx =
          ok (headerBytesList[idx.val]'(by omega)) := by
        rw [array_index_usize_ok render.HEADER_BYTES idx (by simp; exact hlt)]
        congr 1
        have hlen : idx.val < render.HEADER_BYTES.val.length := by
          rw [header_bytes_val, h22]; exact hlt
        rw [arrGet_eq_getElem _ idx.val hlen]
        simp only [header_bytes_val]
      have hadd1 : start + idx = ok (pack (start.val + idx.val)) := usize_add_eq start idx (by omega)
      have hadd1_val : (pack (ty := .Usize) (start.val + idx.val)).val = start.val + idx.val :=
        pack_usize_val (by omega)
      have hupd : Array.update arr (pack (start.val + idx.val)) (headerBytesList[idx.val]'(by omega)) =
          ok (arr.set (pack (start.val + idx.val)) (headerBytesList[idx.val]'(by omega))) :=
        array_update_ok arr _ _ (by simp [hadd1_val]; omega)
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      refine ⟨(arr.set (pack (start.val + idx.val)) (headerBytesList[idx.val]'(by omega)),
          pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · simp [hlt', hsrc, hadd1, hupd, hi1]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec]
        rw [hi1_val]
        conv_rhs => unfold copyFromList
        have hltL : idx.val < headerBytesList.length := by omega
        simp only [hltL, ↓reduceDIte]
    · right
      have hlt' : ¬ (idx < 22#usize) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold copyFromList
      have hgeL : ¬ idx.val < headerBytesList.length := by omega
      simp [hgeL]
  · exact hi

theorem push_header_eq (dst : types.RenderedGuide) :
    render.push_header dst = ok (pushHeaderSpec dst) := by
  unfold render.push_header pushHeaderSpec
  simp only [lift_eq_ok, bind_ok]
  by_cases hle : dst.len.val ≤ 1024
  · have hle' : UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES := by
      rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
    have hsub : types.MAX_GUIDE_BYTES - UScalar.cast .Usize dst.len =
        ok (pack (1024 - dst.len.val)) := by
      have h := usub_eq_ok types.MAX_GUIDE_BYTES (UScalar.cast .Usize dst.len)
        (by rw [U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle)
      simpa only [max_guide_bytes_val, U16.cast_Usize_val_eq] using h
    have hsub_val : (pack (ty := .Usize) (1024 - dst.len.val)).val = 1024 - dst.len.val :=
      pack_usize_val (by omega)
    simp only [hle', ↓reduceIte, hsub, bind_ok]
    by_cases hfit : dst.len.val + 22 ≤ 1024
    · have hge22 : pack (ty := .Usize) (1024 - dst.len.val) ≥ 22#usize := by
        rw [ge_iff_le, UScalar.le_equiv, hsub_val]; simp; omega
      have hadd : UScalar.cast .Usize dst.len + 22#usize = ok (pack (dst.len.val + 22)) := by
        have h := usize_add_eq (UScalar.cast .Usize dst.len) 22#usize
          (by rw [U16.cast_Usize_val_eq]; simp; omega)
        simpa [U16.cast_Usize_val_eq] using h
      have hcast : UScalar.cast .U16 (pack (ty := .Usize) (dst.len.val + 22)) =
          pack (dst.len.val + 22) := by
        rw [cast_usize_u16_eq_pack _ (by rw [pack_usize_val (by omega)]; omega),
          pack_usize_val (by omega)]
      simp only [hge22, hfit, ↓reduceIte]
      rw [push_header_loop_eq dst.buf _ 0#usize (by rw [U16.cast_Usize_val_eq]; exact hfit) (by simp)]
      simp [U16.cast_Usize_val_eq, hadd, hcast]
    · have hge22 : ¬ (pack (ty := .Usize) (1024 - dst.len.val) ≥ 22#usize) := by
        rw [ge_iff_le, UScalar.le_equiv, hsub_val]; simp; omega
      simp [hge22, hfit]
  · have hle' : ¬ (UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES) := by
      rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
    have hfit : ¬ (dst.len.val + 22 ≤ 1024) := by omega
    simp [hle', hfit]

theorem push_prefix12_loop_eq (a : Array Std.U8 1024#usize) (src : Array Std.U8 12#usize)
    (start i : Std.Usize) (hfit : start.val + 12 ≤ 1024) (hi : i.val ≤ 12) :
    render.push_prefix12_loop a src start i = ok (copyFromList a start.val src.val i.val) := by
  let inv : (Array Std.U8 1024#usize × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ 12
  let measure : (Array Std.U8 1024#usize × Std.Usize) → Nat := fun (_, idx) => 12 - idx.val
  let spec : (Array Std.U8 1024#usize × Std.Usize) → Array Std.U8 1024#usize :=
    fun (arr, idx) => copyFromList arr start.val src.val idx.val
  have h12 : src.val.length = 12 := by simp
  unfold render.push_prefix12_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨arr, idx⟩ hidx
    unfold render.push_prefix12_loop.body
    by_cases hlt : idx.val < 12
    · left
      have hlt' : idx < 12#usize := UScalar.lt_imp _ _ hlt
      have hsrc : Array.index_usize src idx = ok (src.val[idx.val]'(by omega)) := by
        rw [array_index_usize_ok src idx (by simp; exact hlt)]
        exact congrArg ok (arrGet_eq_getElem src idx.val (by omega))
      have hadd1 : start + idx = ok (pack (start.val + idx.val)) := usize_add_eq start idx (by omega)
      have hadd1_val : (pack (ty := .Usize) (start.val + idx.val)).val = start.val + idx.val :=
        pack_usize_val (by omega)
      have hupd : Array.update arr (pack (start.val + idx.val)) (src.val[idx.val]'(by omega)) =
          ok (arr.set (pack (start.val + idx.val)) (src.val[idx.val]'(by omega))) :=
        array_update_ok arr _ _ (by simp [hadd1_val]; omega)
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      refine ⟨(arr.set (pack (start.val + idx.val)) (src.val[idx.val]'(by omega)),
          pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · simp [hlt', hsrc, hadd1, hupd, hi1]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec]
        rw [hi1_val]
        conv_rhs => unfold copyFromList
        have hltL : idx.val < src.val.length := by omega
        simp only [hltL, ↓reduceDIte]
    · right
      have hlt' : ¬ (idx < 12#usize) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold copyFromList
      have hgeL : ¬ idx.val < src.val.length := by omega
      simp only [hgeL, ↓reduceDIte]
  · exact hi

theorem push_prefix12_eq (dst : types.RenderedGuide) (src : Array Std.U8 12#usize) :
    render.push_prefix12 dst src = ok (pushPrefix12Spec dst src) := by
  unfold render.push_prefix12 pushPrefix12Spec
  simp only [lift_eq_ok, bind_ok]
  by_cases hle : dst.len.val ≤ 1024
  · have hle' : UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES := by
      rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
    have hsub : types.MAX_GUIDE_BYTES - UScalar.cast .Usize dst.len =
        ok (pack (1024 - dst.len.val)) := by
      have h := usub_eq_ok types.MAX_GUIDE_BYTES (UScalar.cast .Usize dst.len)
        (by rw [U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle)
      simpa only [max_guide_bytes_val, U16.cast_Usize_val_eq] using h
    have hsub_val : (pack (ty := .Usize) (1024 - dst.len.val)).val = 1024 - dst.len.val :=
      pack_usize_val (by omega)
    simp only [hle', ↓reduceIte, hsub, bind_ok]
    by_cases hfit : dst.len.val + 12 ≤ 1024
    · have hge12 : pack (ty := .Usize) (1024 - dst.len.val) ≥ 12#usize := by
        rw [ge_iff_le, UScalar.le_equiv, hsub_val]; simp; omega
      have hadd : UScalar.cast .Usize dst.len + 12#usize = ok (pack (dst.len.val + 12)) := by
        have h := usize_add_eq (UScalar.cast .Usize dst.len) 12#usize
          (by rw [U16.cast_Usize_val_eq]; simp; omega)
        simpa [U16.cast_Usize_val_eq] using h
      have hcast : UScalar.cast .U16 (pack (ty := .Usize) (dst.len.val + 12)) =
          pack (dst.len.val + 12) := by
        rw [cast_usize_u16_eq_pack _ (by rw [pack_usize_val (by omega)]; omega),
          pack_usize_val (by omega)]
      simp only [hge12, hfit, ↓reduceIte]
      rw [push_prefix12_loop_eq dst.buf src _ 0#usize (by rw [U16.cast_Usize_val_eq]; exact hfit) (by simp)]
      simp [U16.cast_Usize_val_eq, hadd, hcast]
    · have hge12 : ¬ (pack (ty := .Usize) (1024 - dst.len.val) ≥ 12#usize) := by
        rw [ge_iff_le, UScalar.le_equiv, hsub_val]; simp; omega
      simp [hge12, hfit]
  · have hle' : ¬ (UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES) := by
      rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
    have hfit : ¬ (dst.len.val + 12 ≤ 1024) := by omega
    simp [hle', hfit]

theorem push_more_suffix_loop_eq (a : Array Std.U8 1024#usize) (start i : Std.Usize)
    (hfit : start.val + 7 ≤ 1024) (hi : i.val ≤ 7) :
    render.push_more_suffix_loop a start i = ok (copyFromList a start.val suffixMoreList i.val) := by
  let inv : (Array Std.U8 1024#usize × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ 7
  let measure : (Array Std.U8 1024#usize × Std.Usize) → Nat := fun (_, idx) => 7 - idx.val
  let spec : (Array Std.U8 1024#usize × Std.Usize) → Array Std.U8 1024#usize :=
    fun (arr, idx) => copyFromList arr start.val suffixMoreList idx.val
  have h7 : suffixMoreList.length = 7 := by decide
  unfold render.push_more_suffix_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨arr, idx⟩ hidx
    unfold render.push_more_suffix_loop.body
    by_cases hlt : idx.val < 7
    · left
      have hlt' : idx < 7#usize := UScalar.lt_imp _ _ hlt
      have hsrc : Array.index_usize render.SUFFIX_MORE idx =
          ok (suffixMoreList[idx.val]'(by omega)) := by
        rw [array_index_usize_ok render.SUFFIX_MORE idx (by simp; exact hlt)]
        congr 1
        have hlen : idx.val < render.SUFFIX_MORE.val.length := by
          rw [suffix_more_val, h7]; exact hlt
        rw [arrGet_eq_getElem _ idx.val hlen]
        simp only [suffix_more_val]
      have hadd1 : start + idx = ok (pack (start.val + idx.val)) := usize_add_eq start idx (by omega)
      have hadd1_val : (pack (ty := .Usize) (start.val + idx.val)).val = start.val + idx.val :=
        pack_usize_val (by omega)
      have hupd : Array.update arr (pack (start.val + idx.val)) (suffixMoreList[idx.val]'(by omega)) =
          ok (arr.set (pack (start.val + idx.val)) (suffixMoreList[idx.val]'(by omega))) :=
        array_update_ok arr _ _ (by simp [hadd1_val]; omega)
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      refine ⟨(arr.set (pack (start.val + idx.val)) (suffixMoreList[idx.val]'(by omega)),
          pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · simp [hlt', hsrc, hadd1, hupd, hi1]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec]
        rw [hi1_val]
        conv_rhs => unfold copyFromList
        have hltL : idx.val < suffixMoreList.length := by omega
        simp only [hltL, ↓reduceDIte]
    · right
      have hlt' : ¬ (idx < 7#usize) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold copyFromList
      have hgeL : ¬ idx.val < suffixMoreList.length := by omega
      simp [hgeL]
  · exact hi

theorem push_more_suffix_eq (dst : types.RenderedGuide) :
    render.push_more_suffix dst = ok (pushMoreSuffixSpec dst) := by
  unfold render.push_more_suffix pushMoreSuffixSpec
  simp only [lift_eq_ok, bind_ok]
  by_cases hle : dst.len.val ≤ 1024
  · have hle' : UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES := by
      rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
    have hsub : types.MAX_GUIDE_BYTES - UScalar.cast .Usize dst.len =
        ok (pack (1024 - dst.len.val)) := by
      have h := usub_eq_ok types.MAX_GUIDE_BYTES (UScalar.cast .Usize dst.len)
        (by rw [U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle)
      simpa only [max_guide_bytes_val, U16.cast_Usize_val_eq] using h
    have hsub_val : (pack (ty := .Usize) (1024 - dst.len.val)).val = 1024 - dst.len.val :=
      pack_usize_val (by omega)
    simp only [hle', ↓reduceIte, hsub, bind_ok]
    by_cases hfit : dst.len.val + 7 ≤ 1024
    · have hge7 : pack (ty := .Usize) (1024 - dst.len.val) ≥ 7#usize := by
        rw [ge_iff_le, UScalar.le_equiv, hsub_val]; simp; omega
      have hadd : UScalar.cast .Usize dst.len + 7#usize = ok (pack (dst.len.val + 7)) := by
        have h := usize_add_eq (UScalar.cast .Usize dst.len) 7#usize
          (by rw [U16.cast_Usize_val_eq]; simp; omega)
        simpa [U16.cast_Usize_val_eq] using h
      have hcast : UScalar.cast .U16 (pack (ty := .Usize) (dst.len.val + 7)) =
          pack (dst.len.val + 7) := by
        rw [cast_usize_u16_eq_pack _ (by rw [pack_usize_val (by omega)]; omega),
          pack_usize_val (by omega)]
      simp only [hge7, hfit, ↓reduceIte]
      rw [push_more_suffix_loop_eq dst.buf _ 0#usize (by rw [U16.cast_Usize_val_eq]; exact hfit) (by simp)]
      simp [U16.cast_Usize_val_eq, hadd, hcast]
    · have hge7 : ¬ (pack (ty := .Usize) (1024 - dst.len.val) ≥ 7#usize) := by
        rw [ge_iff_le, UScalar.le_equiv, hsub_val]; simp; omega
      simp [hge7, hfit]
  · have hle' : ¬ (UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES) := by
      rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
    have hfit : ¬ (dst.len.val + 7 ≤ 1024) := by omega
    simp [hle', hfit]

theorem push_label_loop_eq (a : Array Std.U8 1024#usize) (src : Array Std.U8 64#usize)
    (len start i : Std.Usize) (hlen64 : len.val ≤ 64)
    (hfit : start.val + len.val ≤ 1024) (hi : i.val ≤ len.val) :
    render.push_label_loop a src len start i =
      ok (copyFromList a start.val (src.val.take len.val) i.val) := by
  let inv : (Array Std.U8 1024#usize × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ len.val
  let measure : (Array Std.U8 1024#usize × Std.Usize) → Nat := fun (_, idx) => len.val - idx.val
  let spec : (Array Std.U8 1024#usize × Std.Usize) → Array Std.U8 1024#usize :=
    fun (arr, idx) => copyFromList arr start.val (src.val.take len.val) idx.val
  have htakeLen : (src.val.take len.val).length = len.val := by
    have hp : src.val.length = 64 := by simp
    rw [List.length_take, hp]; omega
  unfold render.push_label_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨arr, idx⟩ hidx
    unfold render.push_label_loop.body
    by_cases hlt : idx.val < len.val
    · left
      have hlt' : idx < len := UScalar.lt_imp _ _ hlt
      have hltT : idx.val < (src.val.take len.val).length := by omega
      have hsrc : Array.index_usize src idx = ok ((src.val.take len.val)[idx.val]'hltT) := by
        rw [array_index_usize_ok src idx (by simp; omega)]
        congr 1
        have hidxS : idx.val < src.val.length := by
          have hp : src.val.length = 64 := by simp
          omega
        rw [arrGet_eq_getElem src idx.val hidxS, List.getElem_take]
      have hadd1 : start + idx = ok (pack (start.val + idx.val)) := usize_add_eq start idx (by omega)
      have hadd1_val : (pack (ty := .Usize) (start.val + idx.val)).val = start.val + idx.val :=
        pack_usize_val (by omega)
      have hupd : Array.update arr (pack (start.val + idx.val)) ((src.val.take len.val)[idx.val]'hltT) =
          ok (arr.set (pack (start.val + idx.val)) ((src.val.take len.val)[idx.val]'hltT)) :=
        array_update_ok arr _ _ (by simp [hadd1_val]; omega)
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      refine ⟨(arr.set (pack (start.val + idx.val)) ((src.val.take len.val)[idx.val]'hltT),
          pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · simp only [hlt', ↓reduceIte, hsrc, hadd1, hupd, hi1, bind_ok]
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec]
        rw [hi1_val]
        conv_rhs => unfold copyFromList
        simp only [hltT, ↓reduceDIte]
    · right
      have hlt' : ¬ (idx < len) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold copyFromList
      have hgeT : ¬ idx.val < (src.val.take len.val).length := by omega
      simp only [hgeT, ↓reduceDIte]
  · exact hi

theorem push_label_eq (dst : types.RenderedGuide) (label : types.LabelBuf) :
    render.push_label dst label = ok (pushLabelSpec dst label) := by
  unfold render.push_label pushLabelSpec labelBytes
  simp only [lift_eq_ok, bind_ok]
  by_cases h64 : label.len.val ≤ 64
  · have h64' : UScalar.cast .Usize label.len ≤ types.MAX_LABEL_BYTES := by
      rw [UScalar.le_equiv, U8.cast_Usize_val_eq, max_label_bytes_val]; exact h64
    simp only [h64', h64, true_and, ↓reduceIte]
    by_cases hle : dst.len.val ≤ 1024
    · have hle' : UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES := by
        rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
      have hsub : types.MAX_GUIDE_BYTES - UScalar.cast .Usize dst.len =
          ok (pack (1024 - dst.len.val)) := by
        have h := usub_eq_ok types.MAX_GUIDE_BYTES (UScalar.cast .Usize dst.len)
          (by rw [U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle)
        simpa only [max_guide_bytes_val, U16.cast_Usize_val_eq] using h
      have hsub_val : (pack (ty := .Usize) (1024 - dst.len.val)).val = 1024 - dst.len.val :=
        pack_usize_val (by omega)
      simp only [hle', ↓reduceIte, hsub, bind_ok]
      by_cases hfit : dst.len.val + label.len.val ≤ 1024
      · have hgeL : pack (ty := .Usize) (1024 - dst.len.val) ≥ UScalar.cast .Usize label.len := by
          rw [ge_iff_le, UScalar.le_equiv, hsub_val, U8.cast_Usize_val_eq]; omega
        have hadd : UScalar.cast .Usize dst.len + UScalar.cast .Usize label.len =
            ok (pack (dst.len.val + label.len.val)) := by
          have h := usize_add_eq (UScalar.cast .Usize dst.len) (UScalar.cast .Usize label.len)
            (by rw [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq]; omega)
          simpa only [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq] using h
        have hcast : UScalar.cast .U16 (pack (ty := .Usize) (dst.len.val + label.len.val)) =
            pack (dst.len.val + label.len.val) := by
          rw [cast_usize_u16_eq_pack _ (by rw [pack_usize_val (by omega)]; omega),
            pack_usize_val (by omega)]
        simp only [hgeL, hfit, ↓reduceIte]
        rw [push_label_loop_eq dst.buf label.bytes _ _ 0#usize
          (by rw [U8.cast_Usize_val_eq]; exact h64)
          (by rw [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq]; exact hfit) (by simp)]
        simp [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq, hadd, hcast]
      · have hgeL : ¬ (pack (ty := .Usize) (1024 - dst.len.val) ≥ UScalar.cast .Usize label.len) := by
          rw [ge_iff_le, UScalar.le_equiv, hsub_val, U8.cast_Usize_val_eq]; omega
        simp [hgeL, hfit]
    · have hle' : ¬ (UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES) := by
        rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
      have hfit : ¬ (dst.len.val + label.len.val ≤ 1024) := by omega
      simp [hle', hfit]
  · have h64' : ¬ (UScalar.cast .Usize label.len ≤ types.MAX_LABEL_BYTES) := by
      rw [UScalar.le_equiv, U8.cast_Usize_val_eq, max_label_bytes_val]; exact h64
    simp [h64', h64]

theorem push_peer_list_loop_eq (dst : types.RenderedGuide)
    (peerLabels : Array types.LabelBuf 6#usize) (limit i : Std.Usize)
    (hlim : limit.val ≤ 6) (hi : i.val ≤ limit.val) :
    render.push_peer_list_loop dst peerLabels limit i =
      ok (pushPeerListSpec dst peerLabels limit.val i.val) := by
  let inv : (types.RenderedGuide × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ limit.val
  let measure : (types.RenderedGuide × Std.Usize) → Nat := fun (_, idx) => limit.val - idx.val
  let spec : (types.RenderedGuide × Std.Usize) → types.RenderedGuide :=
    fun (d, idx) => pushPeerListSpec d peerLabels limit.val idx.val
  unfold render.push_peer_list_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨d, idx⟩ hidx
    unfold render.push_peer_list_loop.body
    by_cases hlt : idx.val < limit.val
    · left
      have hlt' : idx < limit := UScalar.lt_imp _ _ hlt
      have hidx6 : idx.val < (6#usize).val := by simp; omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      let d1 : types.RenderedGuide :=
        if idx.val > 0 then pushByteSpec (pushByteSpec d 44#u8) 32#u8 else d
      let d2 : types.RenderedGuide := pushLabelSpec d1 (arrGet peerLabels idx.val)
      have hd1 :
          (if idx > 0#usize then do
             let dst2 ← render.push_byte d 44#u8
             render.push_byte dst2 32#u8
           else ok d) = ok d1 := by
        dsimp only [d1]
        by_cases hpos : idx.val > 0
        · have hpos' : idx > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; exact hpos
          simp [hpos', hpos, push_byte_eq]
        · have hpos' : ¬ (idx > 0#usize) := by rw [gt_iff_lt, UScalar.lt_equiv]; exact hpos
          simp [hpos', hpos]
      refine ⟨(d2, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
      · simp only [hlt', ↓reduceIte, hd1, bind_ok,
          array_index_usize_ok peerLabels idx hidx6, push_label_eq, hi1]
        rfl
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, d2, d1]
        rw [hi1_val]
        conv_rhs => unfold pushPeerListSpec
        simp only [hlt, ↓reduceDIte]
    · right
      have hlt' : ¬ (idx < limit) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold pushPeerListSpec
      simp [hlt]
  · exact hi

theorem push_peer_list_eq (dst : types.RenderedGuide)
    (peerLabels : Array types.LabelBuf 6#usize) (count : Std.U8) :
    render.push_peer_list dst peerLabels count =
      ok (pushPeerListSpec dst peerLabels (min count.val 6) 0) := by
  unfold render.push_peer_list
  by_cases hgt : count.val > 6
  · have hgt' : count > types.MAX_GUIDE_PEERS_U8 := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]; exact hgt
    have hmin : min count.val 6 = 6 := by omega
    simp only [hgt', ↓reduceIte, bind_ok]
    rw [push_peer_list_loop_eq dst peerLabels _ 0#usize
      (by rw [U8.cast_Usize_val_eq, max_guide_peers_u8_val]) (by simp)]
    simp [U8.cast_Usize_val_eq, max_guide_peers_u8_val, hmin]
  · have hgt' : ¬ (count > types.MAX_GUIDE_PEERS_U8) := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]; exact hgt
    have hmin : min count.val 6 = count.val := by omega
    simp only [hgt', ↓reduceIte, bind_ok]
    rw [push_peer_list_loop_eq dst peerLabels _ 0#usize
      (by rw [U8.cast_Usize_val_eq]; omega) (by simp)]
    simp [U8.cast_Usize_val_eq, hmin]

theorem validate_render_inputs_eq (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize) :
    render.validate_render_inputs view callerLabel escalationLabel peerLabels =
      liftResult id (validateRenderInputsSpec view callerLabel escalationLabel peerLabels) := by
  unfold render.validate_render_inputs validateRenderInputsSpec
  by_cases hpc6 : view.guide_peer_count.val > 6
  · have hpc6' : view.guide_peer_count > types.MAX_GUIDE_PEERS_U8 := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]; exact hpc6
    simp [hpc6', hpc6, liftResult]
  · have hpc6' : ¬ (view.guide_peer_count > types.MAX_GUIDE_PEERS_U8) := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_guide_peers_u8_val]; exact hpc6
    simp only [hpc6', hpc6, ↓reduceIte]
    cases hcg : view.caller_is_guest
    · simp only [Bool.false_eq_true, Bool.false_and, Bool.not_false, Bool.true_and, ↓reduceIte,
        validate_label_eq]
      cases hcl : validateLabelBool callerLabel
      · simp [validateLabelSpec, hcl, liftResult]
      · simp only [validateLabelSpec, hcl, ↓reduceIte, liftResult, id_eq, bind_ok,
          try_branch_ok, Bool.not_true, Bool.false_eq_true]
        cases hsup : (view.supervisor != types.NO_SEAT)
        · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, validate_peer_labels_eq,
            validatePeerLabelsSpec, hpc6]
          cases peerLabelsOk peerLabels view.guide_peer_count.val 0 <;> simp [liftResult]
        · simp only [Bool.true_and, ↓reduceIte, validate_label_eq]
          cases hel : validateLabelBool escalationLabel
          · simp [validateLabelSpec, hel, liftResult]
          · simp only [validateLabelSpec, hel, ↓reduceIte, liftResult, id_eq, bind_ok,
              try_branch_ok, Bool.not_true, Bool.false_eq_true, validate_peer_labels_eq,
              validatePeerLabelsSpec, hpc6]
            cases peerLabelsOk peerLabels view.guide_peer_count.val 0 <;> simp [liftResult]
    · simp only [Bool.true_and, Bool.not_true, Bool.false_and, ↓reduceIte]
      cases hne0 : (view.guide_peer_count != 0#u8)
      · simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
        cases htr : view.peers_truncated
        · simp only [Bool.false_eq_true, ↓reduceIte, validate_label_eq]
          cases hcl : validateLabelBool callerLabel
          · simp [validateLabelSpec, hcl, liftResult]
          · simp only [validateLabelSpec, hcl, ↓reduceIte, liftResult, id_eq, bind_ok,
              try_branch_ok, Bool.not_true, Bool.false_eq_true]
            cases hgw : (view.gateway != types.NO_SEAT)
            · simp [liftResult]
            · simp only [Bool.true_and, ↓reduceIte, validate_label_eq]
              cases hel : validateLabelBool escalationLabel <;>
                simp [validateLabelSpec, hel, liftResult]
        · simp [liftResult]
      · simp [liftResult]

theorem render_guide_block_eq (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize) :
    render.render_guide_block view callerLabel escalationLabel peerLabels =
      liftResult id (renderGuideBlockSpec view callerLabel escalationLabel peerLabels) := by
  unfold render.render_guide_block renderGuideBlockSpec
  rw [validate_render_inputs_eq]
  cases hv : validateRenderInputsSpec view callerLabel escalationLabel peerLabels with
  | error e => simp [liftResult]
  | ok hasEsc =>
    simp only [liftResult, id_eq, bind_ok, try_branch_ok, push_header_eq,
      push_prefix12_eq, push_label_eq, push_byte_eq, push_peer_list_eq, push_more_suffix_eq]
    have hgt0 : (view.guide_peer_count > 0#u8) ↔ view.guide_peer_count.val > 0 := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp
    cases hasEsc <;> cases view.caller_is_guest <;> cases view.peers_truncated <;>
      by_cases hp : view.guide_peer_count.val > 0 <;>
      simp [hgt0, hp]

end PulseCore.Refinement
