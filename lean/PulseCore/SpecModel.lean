import PulseCore.PulseCore

open Aeneas Aeneas.Std pulse_core

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace PulseCore

/-! ## Core Typeclass Instances & Scalar/Array Utilities -/

deriving instance DecidableEq for types.CoreError, types.RouteMode

instance : Inhabited types.LabelBuf :=
  ⟨⟨Array.repeat 64#usize 0#u8, 0#u8⟩⟩

abbrev Verdict (α : Type) := Except types.CoreError α

def arrGet {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Nat) : α :=
  a.val[i]!

def pack {ty : UScalarTy} (n : Nat) : UScalar ty :=
  UScalar.ofNatCore (n % 2 ^ ty.numBits) (Nat.mod_lt n (Nat.two_pow_pos ty.numBits))

theorem pack_val {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    (pack (ty := ty) n).val = n := by
  simp only [pack, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h]

@[simp] theorem pack_self {ty : UScalarTy} (x : UScalar ty) : pack x.val = x :=
  UScalar.eq_of_val_eq (pack_val x.hBounds)

theorem usize_numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  simp only [UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h => omega
  | inr h => omega

theorem lt_two_pow_usize {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits := by
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by decide) usize_numBits_ge_32
  omega

theorem pack_u8_val {n : Nat} (h : n < 256) : (pack (ty := .U8) n).val = n :=
  pack_val (by simp only [UScalarTy.U8_numBits_eq]; omega)

theorem pack_u16_val {n : Nat} (h : n < 65536) : (pack (ty := .U16) n).val = n :=
  pack_val (by simp only [UScalarTy.U16_numBits_eq]; omega)

theorem pack_usize_val {n : Nat} (h : n < 2 ^ 32) : (pack (ty := .Usize) n).val = n :=
  pack_val (lt_two_pow_usize h)

@[simp] theorem max_seats_val : types.MAX_SEATS.val = 64 := by
  unfold types.MAX_SEATS; simp

@[simp] theorem max_seats_u8_val : types.MAX_SEATS_U8.val = 64 := by
  unfold types.MAX_SEATS_U8; simp

@[simp] theorem max_guide_peers_val : types.MAX_GUIDE_PEERS.val = 6 := by
  unfold types.MAX_GUIDE_PEERS; simp

@[simp] theorem max_guide_peers_u8_val : types.MAX_GUIDE_PEERS_U8.val = 6 := by
  unfold types.MAX_GUIDE_PEERS_U8; simp

@[simp] theorem max_guide_bytes_val : types.MAX_GUIDE_BYTES.val = 1024 := by
  unfold types.MAX_GUIDE_BYTES; simp

@[simp] theorem max_label_bytes_val : types.MAX_LABEL_BYTES.val = 64 := by
  unfold types.MAX_LABEL_BYTES; simp

@[simp] theorem no_seat_val : types.NO_SEAT.val = 255 := by
  unfold types.NO_SEAT; simp

@[simp] theorem max_u64_val : types.MAX_U64.val = 18446744073709551615 := by
  unfold types.MAX_U64; simp

theorem arrGet_eq_getElem {α : Type} [Inhabited α] {n : Usize} (a : Array α n)
    (i : Nat) (h : i < a.val.length) :
    arrGet a i = a.val[i]'h := by
  simp only [arrGet, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem arrGet_set_eq {α : Type} [Inhabited α] {n : Usize} (v : Array α n)
    (i : Usize) (x : α) (h : i.val < n.val) :
    arrGet (v.set i x) i.val = x := by
  have hlen : i.val < (v.val.set i.val x).length := by
    rw [List.length_set, v.property]; exact h
  simp only [arrGet, Array.set_val_eq, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, List.getElem_set_self]
  rfl

theorem arrGet_set_ne {α : Type} [Inhabited α] {n : Usize} (v : Array α n)
    (i : Usize) (j : Nat) (x : α) (hne : j ≠ i.val) :
    arrGet (v.set i x) j = arrGet v j := by
  by_cases hj : j < v.val.length
  · have hlen : j < (v.val.set i.val x).length := by rw [List.length_set]; exact hj
    simp only [arrGet, Array.set_val_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hj, List.getElem_set_ne hne.symm]
  · have hlen : ¬ j < (v.val.set i.val x).length := by rw [List.length_set]; exact hj
    simp only [arrGet, Array.set_val_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hlen),
      List.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem arrGet_repeat {α : Type} [Inhabited α] {n : Usize} (x : α)
    (j : Nat) (h : j < n.val) :
    arrGet (Array.repeat n x) j = x := by
  have hlen : j < (List.replicate n.val x).length := by rw [List.length_replicate]; exact h
  simp only [arrGet, Array.repeat_val, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, List.getElem_replicate]
  rfl

theorem arr_eq_of_arrGet {α : Type} [Inhabited α] {n : Usize} (a b : Array α n)
    (h : ∀ j, j < n.val → arrGet a j = arrGet b j) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [a.property, b.property])
  intro j hja hjb
  have hj : j < n.val := by rw [← a.property]; exact hja
  have hEq := h j hj
  rw [arrGet_eq_getElem a j hja, arrGet_eq_getElem b j hjb] at hEq
  exact hEq

/-! ## Pure Bitmask Model over `Std.U64` -/

def bitAt (mask : Std.U64) (i : Nat) : Bool :=
  mask.bv.getLsbD i

def bitOfMask (k : Nat) : Std.U64 :=
  if k < 64 then ⟨(1#u64).bv <<< k⟩ else 0#u64

def validSeatMask (n : Nat) : Std.U64 :=
  if n = 0 then 0#u64
  else if 64 ≤ n then types.MAX_U64
  else ⟨BitVec.ofNat 64 (2 ^ n - 1)⟩

theorem bitAt_eq_testBit (m : Std.U64) (i : Nat) : bitAt m i = m.val.testBit i := rfl

theorem bitAt_ge_64 {m : Std.U64} {i : Nat} (hi : 64 ≤ i) : bitAt m i = false := by
  rw [bitAt_eq_testBit]
  have hm : m.val < 2 ^ 64 := m.hBounds
  have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hpow)

@[simp] theorem bitAt_zero (i : Nat) : bitAt 0#u64 i = false := by
  simp only [bitAt, U64.ofNat_bv]
  exact BitVec.getLsbD_zero

@[simp] theorem bitAt_one (i : Nat) : bitAt 1#u64 i = decide (i = 0) := by
  rw [bitAt_eq_testBit]
  have h1 : (1#u64).val = 2 ^ 0 := rfl
  rw [h1, Nat.testBit_two_pow]
  by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem bitAt_max_u64 (i : Nat) : bitAt types.MAX_U64 i = decide (i < 64) := by
  rw [bitAt_eq_testBit, max_u64_val]
  have h : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

@[simp] theorem bitAt_and (a b : Std.U64) (i : Nat) :
    bitAt (a &&& b) i = (bitAt a i && bitAt b i) := by
  simp only [bitAt, UScalar.bv_and, BitVec.getLsbD_and]

@[simp] theorem bitAt_or (a b : Std.U64) (i : Nat) :
    bitAt (a ||| b) i = (bitAt a i || bitAt b i) := by
  simp only [bitAt, UScalar.bv_or, BitVec.getLsbD_or]

@[simp] theorem bitAt_not (a : Std.U64) (i : Nat) :
    bitAt (~~~a) i = (decide (i < 64) && !bitAt a i) := by
  simp only [bitAt, UScalar.bv_not, BitVec.getLsbD_not, UScalarTy.U64_numBits_eq]

@[simp] theorem bitAt_bitOfMask (k i : Nat) :
    bitAt (bitOfMask k) i = decide (i < 64 ∧ i = k) := by
  unfold bitOfMask
  by_cases hk : k < 64
  · simp only [hk, ↓reduceIte, bitAt, UScalar.bv_mk_apply, BitVec.getLsbD_shiftLeft,
      UScalarTy.U64_numBits_eq]
    have h1 : (1#u64).bv.getLsbD (i - k) = decide (i - k = 0) := bitAt_one (i - k)
    rw [h1]
    by_cases hi : i < 64
    · by_cases heq : i = k
      · subst heq; simp [hi]
      · by_cases hik : i < k
        · simp [hi, hik, heq]
        · have hsub : i - k ≠ 0 := by omega
          simp [hi, hik, heq, hsub]
    · simp [hi]
  · simp only [hk, ↓reduceIte, bitAt_zero]
    symm
    simp only [decide_eq_false_iff_not]
    omega

@[simp] theorem bitAt_validSeatMask (n i : Nat) :
    bitAt (validSeatMask n) i = decide (i < 64 ∧ i < n) := by
  unfold validSeatMask
  by_cases hn0 : n = 0
  · simp [hn0]
  · by_cases hn64 : 64 ≤ n
    · simp only [hn0, hn64, ↓reduceIte, bitAt_max_u64]
      by_cases hi : i < 64
      · simp [hi]; omega
      · simp [hi]
    · simp only [hn0, hn64, ↓reduceIte]
      rw [bitAt_eq_testBit]
      have hlt : 2 ^ n - 1 < 2 ^ 64 := by
        have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        omega
      have hval : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (2 ^ n - 1))).val = 2 ^ n - 1 := by
        change (BitVec.ofNat 64 (2 ^ n - 1)).toNat = 2 ^ n - 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [hval, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < n
      · simp [hi]; omega
      · simp [hi]

theorem u64_eq_of_bitAt (a b : Std.U64) (h : ∀ i, i < 64 → bitAt a i = bitAt b i) : a = b := by
  apply U64.bv_eq_imp_eq
  exact BitVec.eq_of_getLsbD_eq_iff.mpr h

theorem u64_eq_zero_iff (a : Std.U64) : a = 0#u64 ↔ ∀ i, i < 64 → bitAt a i = false := by
  constructor
  · intro h i _
    rw [h, bitAt_zero]
  · intro h
    apply u64_eq_of_bitAt
    intro i hi
    rw [h i hi, bitAt_zero]

theorem u64_and_not_eq_zero_iff (a b : Std.U64) :
    (a &&& ~~~b) = 0#u64 ↔ ∀ i, i < 64 → bitAt a i = true → bitAt b i = true := by
  rw [u64_eq_zero_iff]
  constructor
  · intro h i hi ha
    have h0 := h i hi
    simp only [bitAt_and, bitAt_not, hi, decide_true, Bool.true_and, ha, Bool.true_and] at h0
    cases hb : bitAt b i
    · simp [hb] at h0
    · rfl
  · intro h i hi
    simp only [bitAt_and, bitAt_not, hi, decide_true, Bool.true_and]
    cases ha : bitAt a i
    · rfl
    · simp [h i hi ha]

theorem u64_and_eq_zero_iff (a b : Std.U64) :
    (a &&& b) = 0#u64 ↔ ∀ i, i < 64 → ¬(bitAt a i = true ∧ bitAt b i = true) := by
  rw [u64_eq_zero_iff]
  constructor
  · intro h i hi ⟨ha, hb⟩
    have h0 := h i hi
    simp [bitAt_and, ha, hb] at h0
  · intro h i hi
    simp only [bitAt_and]
    cases ha : bitAt a i <;> cases hb : bitAt b i
    · rfl
    · rfl
    · rfl
    · exact False.elim (h i hi ⟨ha, hb⟩)

/-! ## Caller Check & Active Seat Model -/

def ActiveSeat (g : types.PolicyGraph) (s : Nat) : Prop :=
  1 ≤ g.seat_count.val ∧ g.seat_count.val ≤ 64 ∧ s < g.seat_count.val ∧
  bitAt g.revoked_mask s = false

def checkCallerSpec (g : types.PolicyGraph) (caller : Std.U8) : Verdict Unit :=
  if g.seat_count.val = 0 ∨ g.seat_count.val > 64 then .error .SeatCountOutOfBounds
  else if caller.val ≥ g.seat_count.val then .error .CallerUnknown
  else if bitAt g.revoked_mask caller.val then .error .Revoked
  else .ok ()

theorem checkCallerSpec_ok_iff (g : types.PolicyGraph) (caller : Std.U8) :
    checkCallerSpec g caller = .ok () ↔ ActiveSeat g caller.val := by
  unfold checkCallerSpec ActiveSeat
  by_cases hsc : g.seat_count.val = 0 ∨ g.seat_count.val > 64
  · simp [hsc]; omega
  · simp only [hsc, ↓reduceIte]
    by_cases hcu : caller.val ≥ g.seat_count.val
    · simp [hcu]
    · simp only [hcu, ↓reduceIte]
      cases hrev : bitAt g.revoked_mask caller.val with
      | false => simp; omega
      | true => simp

/-! ## FSPEC-001: Visibility, Canonical Peer Selection & Noninterference -/

def effectiveObserveRaw (g : types.PolicyGraph) (caller : Std.U8) : Std.U64 :=
  let active := validSeatMask g.seat_count.val &&& ~~~g.revoked_mask
  let selfBit := bitOfMask caller.val
  if bitAt g.is_guest caller.val then
    let gw := arrGet g.gateway_target caller.val
    if gw.val < g.seat_count.val ∧ gw ≠ caller ∧ bitAt g.is_gateway gw.val ∧
       bitAt active gw.val ∧ bitAt (arrGet g.observe_grants caller.val) gw.val then
      selfBit ||| bitOfMask gw.val
    else
      selfBit
  else
    (arrGet g.observe_grants caller.val &&& active) ||| selfBit

def effectiveObserveSpec (g : types.PolicyGraph) (caller : Std.U8) : Verdict Std.U64 :=
  match checkCallerSpec g caller with
  | .error e => .error e
  | .ok () => .ok (effectiveObserveRaw g caller)

def canObserveSpec (g : types.PolicyGraph) (caller target : Std.U8) : Verdict Bool :=
  match effectiveObserveSpec g caller with
  | .error e => .error e
  | .ok m => .ok (bitAt m target.val)

def effectiveMessageRaw (g : types.PolicyGraph) (caller : Std.U8) : Std.U64 :=
  (effectiveObserveRaw g caller &&& arrGet g.message_grants caller.val) &&&
    ~~~bitOfMask caller.val

def effectiveMessageSpec (g : types.PolicyGraph) (caller : Std.U8) : Verdict Std.U64 :=
  match effectiveObserveSpec g caller with
  | .error e => .error e
  | .ok obs =>
    .ok ((obs &&& arrGet g.message_grants caller.val) &&& ~~~bitOfMask caller.val)

/-- Strictly ascending list of all set bit indices `< 64` in `mask`. -/
def maskBits (mask : Std.U64) : List Nat :=
  (List.range 64).filter (fun i => bitAt mask i)

def popcount64 (mask : Std.U64) : Nat :=
  (maskBits mask).length

theorem maskBits_pairwise_lt (mask : Std.U64) : List.Pairwise (· < ·) (maskBits mask) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_maskBits (mask : Std.U64) (x : Nat) :
    x ∈ maskBits mask ↔ x < 64 ∧ bitAt mask x = true := by
  simp [maskBits, List.mem_filter, List.mem_range]

theorem eq_of_pairwise_lt_mem_iff :
    ∀ (l1 l2 : List Nat),
      List.Pairwise (· < ·) l1 →
      List.Pairwise (· < ·) l2 →
      (∀ x, x ∈ l1 ↔ x ∈ l2) →
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: ys, _, _, hmem => by
    have hb : b ∈ ([] : List Nat) := (hmem b).mpr (by simp)
    simp at hb
  | a :: xs, [], _, _, hmem => by
    have ha : a ∈ ([] : List Nat) := (hmem a).mp (by simp)
    simp at ha
  | a :: xs, b :: ys, hp1, hp2, hmem => by
    rw [List.pairwise_cons] at hp1 hp2
    have hab : b ≤ a := by
      have ha2 : a ∈ b :: ys := (hmem a).mp (by simp)
      simp only [List.mem_cons] at ha2
      rcases ha2 with rfl | hmem_ys
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hp2.1 a hmem_ys)
    have hba : a ≤ b := by
      have hb1 : b ∈ a :: xs := (hmem b).mpr (by simp)
      simp only [List.mem_cons] at hb1
      rcases hb1 with rfl | hmem_xs
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hp1.1 b hmem_xs)
    have heq : a = b := Nat.le_antisymm hba hab
    subst heq
    congr 1
    apply eq_of_pairwise_lt_mem_iff xs ys hp1.2 hp2.2
    intro x
    constructor
    · intro hx
      have hne : x ≠ a := Nat.ne_of_gt (hp1.1 x hx)
      have hx2 : x ∈ a :: ys := (hmem x).mp (List.mem_cons_of_mem a hx)
      simp only [List.mem_cons] at hx2
      exact hx2.resolve_left hne
    · intro hx
      have hne : x ≠ a := Nat.ne_of_gt (hp2.1 x hx)
      have hx1 : x ∈ a :: xs := (hmem x).mpr (List.mem_cons_of_mem a hx)
      simp only [List.mem_cons] at hx1
      exact hx1.resolve_left hne

theorem maskBits_map_of_order_iso (m1 m2 : Std.U64) (phi : Nat → Nat)
    (hmono : ∀ a b, a < 64 → b < 64 → bitAt m1 a = true → bitAt m1 b = true → a < b → phi a < phi b)
    (hmaps : ∀ t, t < 64 → bitAt m1 t = true → phi t < 64 ∧ bitAt m2 (phi t) = true)
    (hsurj : ∀ u, u < 64 → bitAt m2 u = true → ∃ t, t < 64 ∧ bitAt m1 t = true ∧ phi t = u) :
    maskBits m2 = (maskBits m1).map phi := by
  have hp2 : List.Pairwise (· < ·) (maskBits m2) := maskBits_pairwise_lt m2
  have hp1 : List.Pairwise (· < ·) ((maskBits m1).map phi) := by
    rw [List.pairwise_map]
    refine (maskBits_pairwise_lt m1).imp_of_mem (fun {a b} ha hb hlt => ?_)
    have ha' := (mem_maskBits m1 a).mp ha
    have hb' := (mem_maskBits m1 b).mp hb
    exact hmono a b ha'.1 hb'.1 ha'.2 hb'.2 hlt
  apply eq_of_pairwise_lt_mem_iff (maskBits m2) ((maskBits m1).map phi) hp2 hp1
  intro y
  rw [mem_maskBits, List.mem_map]
  constructor
  · rintro ⟨hy64, hym2⟩
    obtain ⟨t, ht64, htm1, rfl⟩ := hsurj y hy64 hym2
    exact ⟨t, (mem_maskBits m1 t).mpr ⟨ht64, htm1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rw [mem_maskBits] at ht
    exact hmaps t ht.1 ht.2

def collectPeersSpec (peer_mask : Std.U64) (guide_peers : Array Std.U8 6#usize)
    (vis_cnt guide_cnt : Std.U8) (i : Nat) :
    Array Std.U8 6#usize × Std.U8 × Std.U8 :=
  if h : i < 64 then
    let seat : Std.U8 := pack i
    if bitAt peer_mask i then
      let vis_cnt' : Std.U8 := pack (vis_cnt.val + 1)
      let (gp', gc') :=
        if guide_cnt.val < 6 then
          (guide_peers.set (UScalar.cast .Usize guide_cnt) seat, pack (guide_cnt.val + 1))
        else
          (guide_peers, guide_cnt)
      collectPeersSpec peer_mask gp' vis_cnt' gc' (i + 1)
    else
      collectPeersSpec peer_mask guide_peers vis_cnt guide_cnt (i + 1)
  else
    (guide_peers, vis_cnt, guide_cnt)
termination_by 64 - i

private theorem collectPeersSpec_inv (peer_mask : Std.U64) :
    ∀ rem i (gp : Array Std.U8 6#usize) (vc gc : Std.U8),
      i + rem = 64 →
      (let pref := (List.range i).filter (fun j => bitAt peer_mask j)
       vc.val = pref.length ∧
       gc.val = min pref.length 6 ∧
       (∀ k, k < 6 →
         if _hk : k < gc.val then (arrGet gp k).val = pref[k]!
         else arrGet gp k = types.NO_SEAT)) →
      let res := collectPeersSpec peer_mask gp vc gc i
      res.2.1.val = (maskBits peer_mask).length ∧
      res.2.2.val = min (maskBits peer_mask).length 6 ∧
      (∀ k, k < 6 →
        if _hk : k < res.2.2.val then (arrGet res.1 k).val = (maskBits peer_mask)[k]!
        else arrGet res.1 k = types.NO_SEAT) := by
  intro rem
  induction rem with
  | zero =>
    intro i gp vc gc hi hinv
    have hi64 : i = 64 := by omega
    subst hi64
    unfold collectPeersSpec
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact hinv
  | succ r ih =>
    intro i gp vc gc hi hinv
    have hilt : i < 64 := by omega
    unfold collectPeersSpec
    simp only [hilt, ↓reduceDIte]
    obtain ⟨hvc, hgc, hgp⟩ := hinv
    have hprefLen : ((List.range i).filter (fun j => bitAt peer_mask j)).length ≤ i := by
      have h1 := List.length_filter_le (fun j => bitAt peer_mask j) (List.range i)
      simp only [List.length_range] at h1
      exact h1
    have hrange : List.range (i + 1) = List.range i ++ [i] := List.range_succ
    cases hbit : bitAt peer_mask i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (i + 1) gp vc gc (by omega)
      have hfilt : (List.range (i + 1)).filter (fun j => bitAt peer_mask j) =
          (List.range i).filter (fun j => bitAt peer_mask j) := by
        rw [hrange, List.filter_append]
        simp [hbit]
      rw [hfilt]
      exact ⟨hvc, hgc, hgp⟩
    · simp only [↓reduceIte]
      have hfilt : (List.range (i + 1)).filter (fun j => bitAt peer_mask j) =
          (List.range i).filter (fun j => bitAt peer_mask j) ++ [i] := by
        rw [hrange, List.filter_append]
        simp [hbit]
      have hvc_lt : vc.val + 1 < 256 := by omega
      have hvc' : (pack (ty := .U8) (vc.val + 1)).val = vc.val + 1 := pack_u8_val hvc_lt
      have hseat_val : (pack (ty := .U8) i).val = i := pack_u8_val (by omega)
      by_cases hgc6 : gc.val < 6
      · simp only [hgc6, ↓reduceIte]
        apply ih (i + 1) _ _ _ (by omega)
        have hgc_lt : gc.val + 1 < 256 := by omega
        have hgc' : (pack (ty := .U8) (gc.val + 1)).val = gc.val + 1 := pack_u8_val hgc_lt
        have hpref_lt6 : ((List.range i).filter (fun j => bitAt peer_mask j)).length < 6 := by omega
        have hgc_eq_len : gc.val = ((List.range i).filter (fun j => bitAt peer_mask j)).length := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hfilt, List.length_append, List.length_singleton, hvc', hvc]
        · rw [hfilt, List.length_append, List.length_singleton, hgc']
          omega
        · intro k hk6
          rw [hfilt]
          by_cases hklt : k < gc.val
          · have hklt' : k < (pack (ty := .U8) (gc.val + 1)).val := by omega
            simp only [hklt', ↓reduceDIte]
            have hne : k ≠ (UScalar.cast .Usize gc).val := by
              rw [U8.cast_Usize_val_eq]; omega
            rw [arrGet_set_ne _ _ _ _ hne]
            have hprev := hgp k hk6
            simp only [hklt, ↓reduceDIte] at hprev
            rw [hprev]
            have hkl : k < ((List.range i).filter (fun j => bitAt peer_mask j)).length := by omega
            have hkl' : k < ((List.range i).filter (fun j => bitAt peer_mask j) ++ [i]).length := by
              rw [List.length_append]; omega
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
              List.getElem?_eq_getElem hkl', List.getElem_append_left hkl]
          · by_cases hkeq : k = gc.val
            · subst hkeq
              have hklt' : gc.val < (pack (ty := .U8) (gc.val + 1)).val := by omega
              simp only [hklt', ↓reduceDIte]
              have hcast : (UScalar.cast .Usize gc).val = gc.val := U8.cast_Usize_val_eq gc
              have hset : arrGet (gp.set (UScalar.cast .Usize gc) (pack i)) gc.val = pack i := by
                have h6 : (UScalar.cast .Usize gc).val < (6#usize).val := by
                  simp [hcast]; exact hgc6
                have h := arrGet_set_eq gp (UScalar.cast .Usize gc) (pack i) h6
                rw [hcast] at h
                exact h
              rw [hset, hseat_val]
              have hkl' : gc.val < ((List.range i).filter (fun j => bitAt peer_mask j) ++ [i]).length := by
                rw [List.length_append, List.length_singleton]; omega
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl']
              have hge : ((List.range i).filter (fun j => bitAt peer_mask j)).length ≤ gc.val := by omega
              rw [List.getElem_append_right hge]
              have hsub : gc.val - ((List.range i).filter (fun j => bitAt peer_mask j)).length = 0 := by omega
              simp [hsub]
            · have hnge : ¬ k < (pack (ty := .U8) (gc.val + 1)).val := by omega
              simp only [hnge, ↓reduceDIte]
              have hne : k ≠ (UScalar.cast .Usize gc).val := by
                rw [U8.cast_Usize_val_eq]; omega
              rw [arrGet_set_ne _ _ _ _ hne]
              have hprev := hgp k hk6
              simp only [hklt, ↓reduceDIte] at hprev
              exact hprev
      · simp only [hgc6, ↓reduceIte]
        apply ih (i + 1) _ _ _ (by omega)
        have hpref_ge6 : 6 ≤ ((List.range i).filter (fun j => bitAt peer_mask j)).length := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hfilt, List.length_append, List.length_singleton, hvc', hvc]
        · rw [hfilt, List.length_append, List.length_singleton]
          omega
        · intro k hk6
          rw [hfilt]
          have hprev := hgp k hk6
          have hklt : k < gc.val := by omega
          simp only [hklt, ↓reduceDIte] at hprev ⊢
          rw [hprev]
          have hkl : k < ((List.range i).filter (fun j => bitAt peer_mask j)).length := by omega
          have hkl' : k < ((List.range i).filter (fun j => bitAt peer_mask j) ++ [i]).length := by
            rw [List.length_append]; omega
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
            List.getElem?_eq_getElem hkl', List.getElem_append_left hkl]

theorem collectPeersSpec_props (peer_mask : Std.U64) :
    let res := collectPeersSpec peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0
    res.2.1.val = popcount64 peer_mask ∧
    res.2.2.val = min (popcount64 peer_mask) 6 ∧
    (∀ k, k < 6 →
      if _hk : k < res.2.2.val then (arrGet res.1 k).val = (maskBits peer_mask)[k]!
      else arrGet res.1 k = types.NO_SEAT) := by
  have h := collectPeersSpec_inv peer_mask 64 0 (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 rfl
  apply h
  refine ⟨by simp, by simp, ?_⟩
  intro k hk6
  have h0 : ¬ k < (0#u8).val := by simp
  simp only [h0, ↓reduceDIte]
  exact arrGet_repeat types.NO_SEAT k (by simpa using hk6)

def projectViewRaw (g : types.PolicyGraph) (caller : Std.U8) : types.ProjectedView :=
  let visible_mask := effectiveObserveRaw g caller
  let messageable_mask := effectiveMessageRaw g caller
  let caller_is_guest := bitAt g.is_guest caller.val
  let ep :=
    if caller_is_guest then
      let gw := arrGet g.gateway_target caller.val
      let resolved_gw :=
        if gw.val < g.seat_count.val ∧ gw ≠ caller ∧ bitAt g.is_gateway gw.val ∧
           bitAt g.revoked_mask gw.val = false ∧ bitAt visible_mask gw.val then
          gw
        else
          types.NO_SEAT
      (types.NO_SEAT, resolved_gw, 0#u64)
    else
      let raw_sup := arrGet g.supervisors caller.val
      let resolved_sup :=
        if raw_sup.val < g.seat_count.val ∧ raw_sup ≠ caller ∧ bitAt visible_mask raw_sup.val then
          raw_sup
        else
          types.NO_SEAT
      let peers := (visible_mask &&& ~~~bitOfMask caller.val) &&& ~~~bitOfMask resolved_sup.val
      (resolved_sup, types.NO_SEAT, peers)
  let supervisor := ep.1
  let gateway := ep.2.1
  let peer_mask := ep.2.2
  let cp := collectPeersSpec peer_mask (Array.repeat 6#usize types.NO_SEAT) 0#u8 0#u8 0
  let guide_peers := cp.1
  let visible_peer_count := cp.2.1
  let guide_peer_count := cp.2.2
  {
    caller := caller,
    caller_is_guest := caller_is_guest,
    supervisor := supervisor,
    gateway := gateway,
    visible_mask := visible_mask,
    peer_mask := peer_mask,
    messageable_mask := messageable_mask,
    visible_peer_count := visible_peer_count,
    peers_truncated := decide (visible_peer_count > types.MAX_GUIDE_PEERS_U8),
    guide_peers := guide_peers,
    guide_peer_count := guide_peer_count,
  }

def projectViewSpec (g : types.PolicyGraph) (caller : Std.U8) : Verdict types.ProjectedView :=
  match checkCallerSpec g caller with
  | .error e => .error e
  | .ok () => .ok (projectViewRaw g caller)

/-- Independent raw active-authorized predicate for `c` in `g` (`CP-VIS-004`). -/
def ActiveAuth (g : types.PolicyGraph) (c t : Nat) : Prop :=
  t < g.seat_count.val ∧ bitAt g.revoked_mask t = false ∧
  (t = c ∨
    if bitAt g.is_guest c then
      let gw := (arrGet g.gateway_target c).val
      t = gw ∧ gw ≠ c ∧ bitAt g.is_gateway gw = true ∧
        bitAt (arrGet g.observe_grants c) gw = true
    else
      bitAt (arrGet g.observe_grants c) t = true)

/-- Strong index-independent low-equivalence between two graphs via an order-preserving
embedding `phi` of caller `c1`'s active authorized set into caller `c2`'s (`CP-VIS-004`). -/
structure LowEq (g1 g2 : types.PolicyGraph) (c1 c2 : Std.U8) (phi : Nat → Nat) : Prop where
  active1 : ActiveSeat g1 c1.val
  active2 : ActiveSeat g2 c2.val
  same_guest : bitAt g1.is_guest c1.val = bitAt g2.is_guest c2.val
  phi_caller : phi c1.val = c2.val
  phi_mono : ∀ a b, ActiveAuth g1 c1.val a → ActiveAuth g1 c1.val b → a < b → phi a < phi b
  phi_maps_auth : ∀ t, ActiveAuth g1 c1.val t → ActiveAuth g2 c2.val (phi t)
  phi_surj_auth : ∀ u, ActiveAuth g2 c2.val u → ∃ t, ActiveAuth g1 c1.val t ∧ phi t = u
  same_supervisor : bitAt g1.is_guest c1.val = false →
    let s1 := (arrGet g1.supervisors c1.val).val
    let s2 := (arrGet g2.supervisors c2.val).val
    (ActiveAuth g1 c1.val s1 ∧ s1 ≠ c1.val → ActiveAuth g2 c2.val s2 ∧ s2 = phi s1) ∧
    (ActiveAuth g2 c2.val s2 ∧ s2 ≠ c2.val → ActiveAuth g1 c1.val s1 ∧ s2 = phi s1)
  same_gateway : bitAt g1.is_guest c1.val = true →
    let gw1 := (arrGet g1.gateway_target c1.val).val
    let gw2 := (arrGet g2.gateway_target c2.val).val
    (ActiveAuth g1 c1.val gw1 ∧ gw1 ≠ c1.val → ActiveAuth g2 c2.val gw2 ∧ gw2 = phi gw1) ∧
    (ActiveAuth g2 c2.val gw2 ∧ gw2 ≠ c2.val → ActiveAuth g1 c1.val gw1 ∧ gw2 = phi gw1)
  same_message_grants : ∀ t, ActiveAuth g1 c1.val t →
    bitAt (arrGet g1.message_grants c1.val) t = bitAt (arrGet g2.message_grants c2.val) (phi t)

/-! ## FSPEC-002: Supervision Acyclicity, Policy Integrity & Escalation -/

def parentAt (sup : Array Std.U8 64#usize) (i : Nat) : Nat :=
  (arrGet sup i).val

def parentPow (n : Nat) (sup : Array Std.U8 64#usize) : Nat → Nat → Option Nat
  | 0, i => some i
  | k + 1, i =>
    match parentPow n sup k i with
    | none => none
    | some j =>
      let p := parentAt sup j
      if p = 255 ∨ p ≥ n then none else some p

def WellFormedSupervision (n : Nat) (sup : Array Std.U8 64#usize) : Prop :=
  1 ≤ n ∧ n ≤ 64 ∧ ∀ i, i < n → parentAt sup i = 255 ∨ parentAt sup i < n

def WellFormedAcyclic (n : Nat) (sup : Array Std.U8 64#usize) : Prop :=
  WellFormedSupervision n sup ∧
  ∀ i, i < n → ∀ k, 1 ≤ k → parentPow n sup k i ≠ some i

theorem parentPow_none_add (n : Nat) (sup : Array Std.U8 64#usize) (i a b : Nat)
    (h : parentPow n sup a i = none) :
    parentPow n sup (a + b) i = none := by
  induction b with
  | zero => exact h
  | succ d ih =>
    rw [Nat.add_succ, parentPow, ih]

theorem parentPow_add (n : Nat) (sup : Array Std.U8 64#usize) (i a b j : Nat)
    (h : parentPow n sup a i = some j) :
    parentPow n sup (a + b) i = parentPow n sup b j := by
  induction b with
  | zero => exact h
  | succ d ih =>
    rw [Nat.add_succ, parentPow, ih, parentPow]

theorem parentPow_lt (n : Nat) (sup : Array Std.U8 64#usize) (k i j : Nat)
    (hi : i < n) (h : parentPow n sup k i = some j) : j < n := by
  induction k generalizing j with
  | zero =>
    simp only [parentPow, Option.some.injEq] at h
    omega
  | succ m ih =>
    simp only [parentPow] at h
    cases hm : parentPow n sup m i with
    | none => rw [hm] at h; cases h
    | some x =>
      rw [hm] at h
      dsimp only at h
      by_cases hbad : parentAt sup x = 255 ∨ parentAt sup x ≥ n
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h
        simp only [Option.some.injEq] at h
        omega

theorem pigeonhole_nat (n : Nat) :
    ∀ f : Nat → Nat, (∀ t, t ≤ n → f t < n) → ∃ a b, a < b ∧ b ≤ n ∧ f a = f b := by
  induction n with
  | zero =>
    intro f hf
    exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ m ih =>
    intro f hf
    by_cases hhit : ∃ t, t ≤ m ∧ f t = m
    · obtain ⟨t0, ht0, hft0⟩ := hhit
      by_cases hhit2 : ∃ t, t ≤ m + 1 ∧ t ≠ t0 ∧ f t = m
      · obtain ⟨t1, ht1, hne, hft1⟩ := hhit2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨t1, t0, hlt, Nat.le_trans ht0 (Nat.le_succ m), hft1.trans hft0.symm⟩
        · exact ⟨t0, t1, hgt, ht1, hft0.trans hft1.symm⟩
      · let g : Nat → Nat := fun k => if k < t0 then f k else f (k + 1)
        have hg : ∀ k, k ≤ m → g k < m := by
          intro k hk
          dsimp only [g]
          split
          · rename_i hlt
            have hne : k ≠ t0 := Nat.ne_of_lt hlt
            have hle : k ≤ m + 1 := Nat.le_trans hk (Nat.le_succ m)
            have hltS := hf k hle
            have hnem : f k ≠ m := fun heq => hhit2 ⟨k, hle, hne, heq⟩
            omega
          · rename_i hge
            have hne : k + 1 ≠ t0 := by omega
            have hle : k + 1 ≤ m + 1 := Nat.succ_le_succ hk
            have hltS := hf (k + 1) hle
            have hnem : f (k + 1) ≠ m := fun heq => hhit2 ⟨k + 1, hle, hne, heq⟩
            omega
        obtain ⟨a, b, hab, hbm, hgab⟩ := ih g hg
        dsimp only [g] at hgab
        split at hgab <;> split at hgab
        · exact ⟨a, b, hab, Nat.le_trans hbm (Nat.le_succ m), hgab⟩
        · exact ⟨a, b + 1, by omega, Nat.succ_le_succ hbm, hgab⟩
        · omega
        · exact ⟨a + 1, b + 1, Nat.succ_lt_succ hab, Nat.succ_le_succ hbm, hgab⟩
    · have hf' : ∀ t, t ≤ m → f t < m := by
        intro t ht
        have hltS := hf t (Nat.le_trans ht (Nat.le_succ m))
        have hnem : f t ≠ m := fun heq => hhit ⟨t, ht, heq⟩
        omega
      obtain ⟨a, b, hab, hbm, hfab⟩ := ih f hf'
      exact ⟨a, b, hab, Nat.le_trans hbm (Nat.le_succ m), hfab⟩

theorem wellFormedAcyclic_iff_terminates (n : Nat) (sup : Array Std.U8 64#usize) :
    WellFormedAcyclic n sup ↔
      WellFormedSupervision n sup ∧ ∀ i, i < n → parentPow n sup n i = none := by
  constructor
  · rintro ⟨hwf, hacyc⟩
    refine ⟨hwf, ?_⟩
    intro i hi
    by_contra hne
    have hall : ∀ t, t ≤ n → ∃ v, parentPow n sup t i = some v ∧ v < n := by
      intro t ht
      cases ht_eq : parentPow n sup t i with
      | none =>
        have hnone : parentPow n sup n i = none := by
          have := parentPow_none_add n sup i t (n - t) ht_eq
          rwa [Nat.add_sub_of_le ht] at this
        exact absurd hnone hne
      | some v => exact ⟨v, rfl, parentPow_lt n sup t i v hi ht_eq⟩
    let f : Nat → Nat := fun t => (parentPow n sup t i).getD 0
    have hf_eq : ∀ t, t ≤ n → parentPow n sup t i = some (f t) ∧ f t < n := by
      intro t ht
      obtain ⟨v, hv, hlt⟩ := hall t ht
      have hfv : f t = v := by simp [f, hv]
      rw [hfv]
      exact ⟨hv, hlt⟩
    obtain ⟨a, b, hab, hbn, hfab⟩ := pigeonhole_nat n f (fun t ht => (hf_eq t ht).2)
    have ha := hf_eq a (Nat.le_trans (Nat.le_of_lt hab) hbn)
    have hb := hf_eq b hbn
    have hcyc : parentPow n sup (b - a) (f a) = some (f a) := by
      have hadd := parentPow_add n sup i a (b - a) (f a) ha.1
      rw [Nat.add_sub_of_le (Nat.le_of_lt hab), hb.1, ← hfab] at hadd
      exact hadd.symm
    exact hacyc (f a) ha.2 (b - a) (by omega) hcyc
  · rintro ⟨hwf, hterm⟩
    refine ⟨hwf, ?_⟩
    intro i hi k hk hcyc
    have hmul : ∀ m, parentPow n sup (m * k) i = some i := by
      intro m
      induction m with
      | zero => simp [parentPow]
      | succ r ih =>
        rw [Nat.succ_mul]
        rw [parentPow_add n sup i (r * k) k i ih]
        exact hcyc
    have hge : n ≤ n * k := Nat.le_mul_of_pos_right n hk
    have hnone : parentPow n sup (n * k) i = none := by
      have := parentPow_none_add n sup i n (n * k - n) (hterm i hi)
      rwa [Nat.add_sub_of_le hge] at this
    rw [hmul n] at hnone
    cases hnone

def checkSupBoundsSpec (n : Nat) (sup : Array Std.U8 64#usize) (errCode : Std.U8) (i : Nat) : Std.U8 :=
  if h : i < n then
    let errCode' :=
      if errCode = 0#u8 then
        let s := (arrGet sup i).val
        if s ≠ 255 ∧ s ≥ n then 1#u8
        else if s = i then 2#u8
        else errCode
      else errCode
    checkSupBoundsSpec n sup errCode' (i + 1)
  else errCode
termination_by n - i

def checkSupBoundsVerdict (seat_count : Std.U8) (sup : Array Std.U8 64#usize) : Verdict Unit :=
  if seat_count.val = 0 ∨ seat_count.val > 64 then .error .SeatCountOutOfBounds
  else
    let ec := checkSupBoundsSpec seat_count.val sup 0#u8 0
    if ec = 1#u8 then .error .InvalidSupervisor
    else if ec = 2#u8 then .error .SelfSupervision
    else .ok ()

def walkToRootSpec (n : Nat) (sup : Array Std.U8 64#usize) (cur status depth : Std.U8) (steps : Nat) :
    Std.U8 × Std.U8 :=
  if h : steps < n then
    let (cur', status', depth') :=
      if status = 0#u8 then
        let p := arrGet sup cur.val
        if p = types.NO_SEAT then (cur, 1#u8, pack (steps + 1))
        else if p.val ≥ n then (cur, 2#u8, depth)
        else if p = cur then (cur, 3#u8, depth)
        else (p, status, depth)
      else (cur, status, depth)
    walkToRootSpec n sup cur' status' depth' (steps + 1)
  else (status, depth)
termination_by n - steps

def walkToRootVerdict (seat_count : Std.U8) (sup : Array Std.U8 64#usize) (start : Std.U8) :
    Verdict Std.U8 :=
  if seat_count.val = 0 ∨ seat_count.val > 64 then .error .SeatCountOutOfBounds
  else if start.val ≥ seat_count.val then .error .InvalidSupervisor
  else
    let r := walkToRootSpec seat_count.val sup start 0#u8 0#u8 0
    if r.1 = 1#u8 then .ok r.2
    else if r.1 = 2#u8 then .error .InvalidSupervisor
    else if r.1 = 3#u8 then .error .SelfSupervision
    else .error .SupervisionCycle

def checkSupAcyclicSpec (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (firstErr : Verdict Unit) (i : Nat) : Verdict Unit :=
  if h : i < seat_count.val then
    let nextErr :=
      match firstErr with
      | .ok () =>
        match walkToRootVerdict seat_count sup (pack i) with
        | .ok _ => .ok ()
        | .error e => .error e
      | .error e => .error e
    checkSupAcyclicSpec seat_count sup nextErr (i + 1)
  else firstErr
termination_by seat_count.val - i

def checkSupAcyclicVerdict (seat_count : Std.U8) (sup : Array Std.U8 64#usize) : Verdict Unit :=
  if seat_count.val = 0 ∨ seat_count.val > 64 then .error .SeatCountOutOfBounds
  else checkSupAcyclicSpec seat_count sup (.ok ()) 0

def validateSupervisionSpec (seat_count : Std.U8) (sup : Array Std.U8 64#usize) : Verdict Unit :=
  if seat_count.val = 0 ∨ seat_count.val > 64 then .error .SeatCountOutOfBounds
  else
    match checkSupBoundsVerdict seat_count sup with
    | .error e => .error e
    | .ok () => checkSupAcyclicVerdict seat_count sup

def grantBoundsOk (obs msg : Array Std.U64 64#usize) (invalid : Std.U64) (n i : Nat) : Bool :=
  if h : i < n then
    let stepOk := ((arrGet obs i &&& invalid) == 0#u64) && ((arrGet msg i &&& invalid) == 0#u64)
    stepOk && grantBoundsOk obs msg invalid n (i + 1)
  else true
termination_by n - i

def msgImpliesObsOk (obs msg : Array Std.U64 64#usize) (n i : Nat) : Bool :=
  if h : i < n then
    let stepOk := (arrGet msg i &&& ~~~arrGet obs i) == 0#u64
    stepOk && msgImpliesObsOk obs msg n (i + 1)
  else true
termination_by n - i

def guestRuleAtBool (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (is_guest is_gateway : Std.U64) (obs msg : Array Std.U64 64#usize)
    (gw_target : Array Std.U8 64#usize) (revoked : Std.U64) (i : Nat) : Bool :=
  let seat : Std.U8 := pack i
  let s := arrGet sup i
  let supOk := if s != types.NO_SEAT then !bitAt is_guest s.val else true
  let roleOk :=
    if bitAt is_guest i then
      let gw := arrGet gw_target i
      let gwBit := bitOfMask gw.val
      if bitAt revoked i then
        ((arrGet obs i &&& ~~~gwBit) == 0#u64) && ((arrGet msg i &&& ~~~gwBit) == 0#u64)
      else
        decide (gw.val < seat_count.val) && (gw != seat) &&
          bitAt is_gateway gw.val && !bitAt revoked gw.val &&
          (arrGet obs i == gwBit) && (arrGet msg i == gwBit)
    else
      arrGet gw_target i == types.NO_SEAT
  supOk && roleOk

def guestRulesOk (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (is_guest is_gateway : Std.U64) (obs msg : Array Std.U64 64#usize)
    (gw_target : Array Std.U8 64#usize) (revoked : Std.U64) (n i : Nat) : Bool :=
  if h : i < n then
    guestRuleAtBool seat_count sup is_guest is_gateway obs msg gw_target revoked i &&
      guestRulesOk seat_count sup is_guest is_gateway obs msg gw_target revoked n (i + 1)
  else true
termination_by n - i

def supAuthAtBool (sup : Array Std.U8 64#usize) (is_guest : Std.U64)
    (obs msg : Array Std.U64 64#usize) (revoked : Std.U64) (i : Nat) : Bool :=
  if bitAt revoked i || bitAt is_guest i then true
  else
    let p := arrGet sup i
    if p != types.NO_SEAT then
      !bitAt revoked p.val && bitAt (arrGet obs i) p.val && bitAt (arrGet msg i) p.val
    else true

def supAuthOk (sup : Array Std.U8 64#usize) (is_guest : Std.U64)
    (obs msg : Array Std.U64 64#usize) (revoked : Std.U64) (n i : Nat) : Bool :=
  if h : i < n then
    supAuthAtBool sup is_guest obs msg revoked i &&
      supAuthOk sup is_guest obs msg revoked n (i + 1)
  else true
termination_by n - i

def validatePolicySpec (g : types.PolicyGraph) : Verdict Unit :=
  if g.seat_count.val = 0 ∨ g.seat_count.val > 64 then .error .SeatCountOutOfBounds
  else
    let valid := validSeatMask g.seat_count.val
    let invalid := ~~~valid
    if (g.is_guest &&& invalid) ≠ 0#u64 ∨ (g.is_gateway &&& invalid) ≠ 0#u64 ∨
       (g.revoked_mask &&& invalid) ≠ 0#u64 then
      .error .PolicyCorrupt
    else if !grantBoundsOk g.observe_grants g.message_grants invalid g.seat_count.val 0 then
      .error .PolicyCorrupt
    else
      match validateSupervisionSpec g.seat_count g.supervisors with
      | .error e => .error e
      | .ok () =>
        if !msgImpliesObsOk g.observe_grants g.message_grants g.seat_count.val 0 then
          .error .MessageWithoutObserve
        else if (g.is_guest &&& g.is_gateway) ≠ 0#u64 ∨
            !guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
              g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0 then
          .error .GuestDirectGrantForbidden
        else if !supAuthOk g.supervisors g.is_guest g.observe_grants g.message_grants
            g.revoked_mask g.seat_count.val 0 then
          .error .SupervisorNotAuthorized
        else .ok ()

def walkEscSpec (g : types.PolicyGraph) (hops : Array Std.U8 64#usize)
    (cur len status : Std.U8) (step : Nat) : Array Std.U8 64#usize × Std.U8 × Std.U8 :=
  if h : step < g.seat_count.val then
    let (hops', cur', len', status') :=
      if status = 0#u8 then
        let hops1 := hops.set (UScalar.cast .Usize len) cur
        let len1 : Std.U8 := pack (len.val + 1)
        let p := arrGet g.supervisors cur.val
        let (cur1, status1) :=
          if p = types.NO_SEAT then (cur, 1#u8)
          else if p.val ≥ g.seat_count.val then (cur, 2#u8)
          else if p = cur then (cur, 3#u8)
          else if bitAt g.is_guest p.val then (cur, 4#u8)
          else if bitAt g.revoked_mask p.val ||
              !bitAt (arrGet g.observe_grants cur.val) p.val ||
              !bitAt (arrGet g.message_grants cur.val) p.val then (cur, 5#u8)
          else (p, status)
        (hops1, cur1, len1, status1)
      else (hops, cur, len, status)
    walkEscSpec g hops' cur' len' status' (step + 1)
  else (hops, len, status)
termination_by g.seat_count.val - step

def walkEscVerdict (g : types.PolicyGraph) (caller : Std.U8) : Verdict types.EscalationPath :=
  if g.seat_count.val = 0 ∨ g.seat_count.val > 64 then .error .SeatCountOutOfBounds
  else if caller.val ≥ g.seat_count.val then .error .CallerUnknown
  else
    let hops0 := Array.repeat 64#usize types.NO_SEAT
    let r := walkEscSpec g hops0 caller 0#u8 0#u8 0
    if r.2.2 = 1#u8 then
      .ok { hops := r.1, len := r.2.1, terminates_at_root := true, terminates_at_gateway := false }
    else if r.2.2 = 2#u8 then .error .InvalidSupervisor
    else if r.2.2 = 3#u8 then .error .SelfSupervision
    else if r.2.2 = 4#u8 then .error .GuestDirectGrantForbidden
    else if r.2.2 = 5#u8 then .error .SupervisorNotAuthorized
    else .error .SupervisionCycle

def escalationChainSpec (g : types.PolicyGraph) (caller : Std.U8) : Verdict types.EscalationPath :=
  match checkCallerSpec g caller with
  | .error e => .error e
  | .ok () =>
    if bitAt g.is_guest caller.val then
      let gw := arrGet g.gateway_target caller.val
      if gw.val < g.seat_count.val ∧ gw ≠ caller ∧ bitAt g.is_gateway gw.val ∧
         bitAt g.revoked_mask gw.val = false ∧
         bitAt (arrGet g.observe_grants caller.val) gw.val ∧
         bitAt (arrGet g.message_grants caller.val) gw.val then
        let hops0 := Array.repeat 64#usize types.NO_SEAT
        let hops1 := hops0.set 0#usize caller
        let hops2 := hops1.set 1#usize gw
        .ok { hops := hops2, len := 2#u8, terminates_at_root := false, terminates_at_gateway := true }
      else .error .GuestDirectGrantForbidden
    else walkEscVerdict g caller

/-! ### Concrete Positive Witnesses for Supervision Acyclicity (`CP-SUP-001`) -/

def supSingleRoot : Array Std.U8 64#usize :=
  Array.repeat 64#usize types.NO_SEAT

def supTwoRootForest : Array Std.U8 64#usize :=
  Array.from
    (List.ofFn (fun i : Fin 64 =>
      if i.val = 2 then 0#u8
      else if i.val = 3 then 1#u8
      else types.NO_SEAT))
    (by simp)

def supChain64 : Array Std.U8 64#usize :=
  Array.from
    (List.ofFn (fun i : Fin 64 =>
      if i.val = 0 then types.NO_SEAT else pack (i.val - 1)))
    (by simp)

theorem supSingleRoot_acyclic : WellFormedAcyclic 1 supSingleRoot := by
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · intro i hi
    left
    have h := arrGet_repeat (n := 64#usize) types.NO_SEAT i (by simp; omega)
    simp [parentAt, supSingleRoot, h]
  · intro i hi k hk
    cases k with
    | zero => omega
    | succ m =>
      have h1 : parentPow 1 supSingleRoot 1 i = none := by
        have h := arrGet_repeat (n := 64#usize) types.NO_SEAT i (by simp; omega)
        simp [parentPow, parentAt, supSingleRoot, h]
      have hnone := parentPow_none_add 1 supSingleRoot i 1 m h1
      rw [Nat.add_comm] at hnone
      rw [hnone]
      intro h; cases h

theorem supTwoRootForest_acyclic : WellFormedAcyclic 4 supTwoRootForest := by
  have hat : ∀ i, i < 64 →
      parentAt supTwoRootForest i =
        if i = 2 then 0 else if i = 3 then 1 else 255 := by
    intro i hi
    unfold parentAt
    have hlen : i < supTwoRootForest.val.length := by simp [supTwoRootForest, hi]
    rw [arrGet_eq_getElem supTwoRootForest i hlen]
    simp only [supTwoRootForest, Array.from_val, List.getElem_ofFn]
    split_ifs <;> simp
  have hdec : ∀ k i j, i < 4 → parentPow 4 supTwoRootForest k i = some j → j + k ≤ i := by
    intro k
    induction k with
    | zero =>
      intro i j _ h
      simp only [parentPow, Option.some.injEq] at h
      omega
    | succ m ih =>
      intro i j hi h
      simp only [parentPow] at h
      cases hm : parentPow 4 supTwoRootForest m i with
      | none => rw [hm] at h; cases h
      | some x =>
        rw [hm] at h
        dsimp only at h
        have hxm := ih i x hi hm
        have hpx := hat x (by omega)
        by_cases hx2 : x = 2
        · subst hx2
          simp at hpx
          rw [hpx] at h
          simp at h
          omega
        · by_cases hx3 : x = 3
          · subst hx3
            simp at hpx
            rw [hpx] at h
            simp at h
            omega
          · simp [hx2, hx3] at hpx
            rw [hpx] at h
            simp at h
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · intro i hi
    rw [hat i (by omega)]
    split_ifs <;> omega
  · intro i hi k hk hcyc
    have h := hdec k i i hi hcyc
    omega

theorem supChain64_acyclic : WellFormedAcyclic 64 supChain64 := by
  have hat : ∀ i, i < 64 → parentAt supChain64 i = if i = 0 then 255 else i - 1 := by
    intro i hi
    unfold parentAt
    have hlen : i < supChain64.val.length := by simp [supChain64, hi]
    rw [arrGet_eq_getElem supChain64 i hlen]
    simp only [supChain64, Array.from_val, List.getElem_ofFn]
    split_ifs with h0
    · simp
    · exact pack_u8_val (by omega)
  have hdec : ∀ k i j, i < 64 → parentPow 64 supChain64 k i = some j → j + k = i := by
    intro k
    induction k with
    | zero =>
      intro i j _ h
      simp only [parentPow, Option.some.injEq] at h
      omega
    | succ m ih =>
      intro i j hi h
      simp only [parentPow] at h
      cases hm : parentPow 64 supChain64 m i with
      | none => rw [hm] at h; cases h
      | some x =>
        rw [hm] at h
        dsimp only at h
        have hxm := ih i x hi hm
        have hxlt : x < 64 := by omega
        have hpx := hat x hxlt
        by_cases hx0 : x = 0
        · subst hx0
          simp at hpx
          rw [hpx] at h
          simp at h
        · simp [hx0] at hpx
          rw [hpx] at h
          have hno : ¬ (x - 1 = 255 ∨ x - 1 ≥ 64) := by omega
          simp only [hno, ↓reduceIte, Option.some.injEq] at h
          omega
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · intro i hi
    rw [hat i hi]
    split_ifs <;> omega
  · intro i hi k hk hcyc
    have h := hdec k i i hi hcyc
    omega

/-! ## FSPEC-003: Routing, Label Hygiene & Fixed-Template Bounded Rendering -/

def checkRouteSpec (g : types.PolicyGraph) (caller target : Std.U8) : Verdict types.RouteDecision :=
  match effectiveObserveSpec g caller with
  | .error e => .error e
  | .ok obs =>
    match effectiveMessageSpec g caller with
    | .error e => .error e
    | .ok msg =>
      if target = caller ∨ target.val ≥ g.seat_count.val ∨ bitAt obs target.val = false then
        .error .AccessDenied
      else if bitAt msg target.val = false then
        .error .RouteDenied
      else
        let mode :=
          if bitAt g.is_guest caller.val then types.RouteMode.GatewayOnly
          else if target = arrGet g.supervisors caller.val then types.RouteMode.AskSupervisor
          else types.RouteMode.AskPeer
        .ok { caller := caller, target := target, mode := mode }

def checkLocalRouteSpec (caller_is_guest target_is_self target_matches_gateway
    target_is_supervisor target_observed target_messageable : Bool) : Verdict types.RouteMode :=
  if target_is_self then .error .AccessDenied
  else if caller_is_guest then
    if target_matches_gateway && target_observed && target_messageable then .ok .GatewayOnly
    else .error .AccessDenied
  else if !target_observed then .error .AccessDenied
  else if !target_messageable then .error .RouteDenied
  else if target_is_supervisor then .ok .AskSupervisor
  else .ok .AskPeer

def isLabelFirstByte (b : Nat) : Bool :=
  (decide (97 ≤ b) && decide (b ≤ 122)) || (decide (48 ≤ b) && decide (b ≤ 57))

def isLabelByte (b : Nat) : Bool :=
  (decide (97 ≤ b) && decide (b ≤ 122)) || (decide (48 ≤ b) && decide (b ≤ 57)) ||
    decide (b = 46) || decide (b = 95) || decide (b = 45)

def labelSliceOk (a : Array Std.U8 64#usize) (len i : Nat) (prevDot : Bool) : Bool :=
  if h : i < len then
    let b := (arrGet a i).val
    let stepOk := isLabelByte b && !(prevDot && decide (b = 46))
    stepOk && labelSliceOk a len (i + 1) (decide (b = 46))
  else true
termination_by len - i

def LabelValid (label : types.LabelBuf) : Prop :=
  1 ≤ label.len.val ∧ label.len.val ≤ 64 ∧
  isLabelFirstByte (arrGet label.bytes 0).val = true ∧
  (∀ i, i < label.len.val → isLabelByte (arrGet label.bytes i).val = true) ∧
  (∀ i, i + 1 < label.len.val →
    ¬((arrGet label.bytes i).val = 46 ∧ (arrGet label.bytes (i + 1)).val = 46))

def validateLabelBool (label : types.LabelBuf) : Bool :=
  decide (1 ≤ label.len.val) && decide (label.len.val ≤ 64) &&
    isLabelFirstByte (arrGet label.bytes 0).val &&
    labelSliceOk label.bytes label.len.val 0 false

def validateLabelSpec (label : types.LabelBuf) : Verdict Unit :=
  if validateLabelBool label then .ok () else .error .LabelInvalid

theorem labelSliceOk_iff (a : Array Std.U8 64#usize) (len : Nat) :
    ∀ rem i prevDot, i + rem = len →
      (labelSliceOk a len i prevDot = true ↔
        (∀ k, i ≤ k → k < len → isLabelByte (arrGet a k).val = true) ∧
        (prevDot = true → i < len → (arrGet a i).val ≠ 46) ∧
        (∀ k, i ≤ k → k + 1 < len →
          ¬((arrGet a k).val = 46 ∧ (arrGet a (k + 1)).val = 46))) := by
  intro rem
  induction rem with
  | zero =>
    intro i prevDot hi
    have hge : ¬ i < len := by omega
    rw [labelSliceOk, dite_eq_right hge]
    simp only [true_iff]
    refine ⟨by intro k _ _; omega, by intro _ _; omega, by intro k _ _; omega⟩
  | succ r ih =>
    intro i prevDot hi
    have hilt : i < len := by omega
    rw [labelSliceOk, dite_eq_left hilt]
    simp only [Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    have htail := ih (i + 1) (decide ((arrGet a i).val = 46)) (by omega)
    rw [htail]
    constructor
    · rintro ⟨⟨hb, hpd⟩, hbytes, hnext, hadj⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k hik hkl
        by_cases hkeq : k = i
        · subst hkeq; exact hb
        · exact hbytes k (by omega) hkl
      · intro hp _
        rcases hpd with hpfalse | hne
        · rw [hp] at hpfalse; cases hpfalse
        · exact hne
      · intro k hik hkl
        by_cases hkeq : k = i
        · subst hkeq
          rintro ⟨hd1, hd2⟩
          exact hnext (decide_eq_true hd1) hkl hd2
        · exact hadj k (by omega) hkl
    · rintro ⟨hbytes, hpd, hadj⟩
      refine ⟨⟨hbytes i (Nat.le_refl i) hilt, ?_⟩, ?_, ?_, ?_⟩
      · cases prevDot
        · exact Or.inl rfl
        · exact Or.inr (hpd rfl hilt)
      · intro k hik hkl
        exact hbytes k (by omega) hkl
      · intro hdec hlt
        simp only [decide_eq_true_eq] at hdec
        intro hnext
        exact hadj i (Nat.le_refl i) hlt ⟨hdec, hnext⟩
      · intro k hik hkl
        exact hadj k (by omega) hkl

theorem validateLabelBool_iff_valid (label : types.LabelBuf) :
    validateLabelBool label = true ↔ LabelValid label := by
  unfold validateLabelBool LabelValid
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hslice := labelSliceOk_iff label.bytes label.len.val label.len.val 0 false (by omega)
  rw [hslice]
  constructor
  · rintro ⟨⟨⟨h1, h64⟩, h0⟩, hbytes, _, hadj⟩
    exact ⟨h1, h64, h0, fun i hi => hbytes i (Nat.zero_le i) hi,
      fun i hi => hadj i (Nat.zero_le i) hi⟩
  · rintro ⟨h1, h64, h0, hbytes, hadj⟩
    exact ⟨⟨⟨h1, h64⟩, h0⟩, fun k _ hk => hbytes k hk, (fun hf => by cases hf),
      fun k _ hk => hadj k hk⟩

theorem isLabelByte_safe (b : Nat) (h : isLabelByte b = true) :
    32 ≤ b ∧ b ≤ 126 ∧ b ≠ 32 ∧ b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 127 ∧ b < 128 := by
  unfold isLabelByte at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

def peerLabelsOk (peerLabels : Array types.LabelBuf 6#usize) (limit i : Nat) : Bool :=
  if h : i < limit then
    validateLabelBool (arrGet peerLabels i) && peerLabelsOk peerLabels limit (i + 1)
  else true
termination_by limit - i

theorem peerLabelsOk_iff (peerLabels : Array types.LabelBuf 6#usize) (limit : Nat) :
    ∀ rem i, i + rem = limit →
      (peerLabelsOk peerLabels limit i = true ↔
        ∀ k, i ≤ k → k < limit → LabelValid (arrGet peerLabels k)) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < limit := by omega
    unfold peerLabelsOk
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hilt : i < limit := by omega
    unfold peerLabelsOk
    simp only [hilt, ↓reduceDIte, Bool.and_eq_true, validateLabelBool_iff_valid]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨hiOk, hrest⟩ k hik hkl
      by_cases hkeq : k = i
      · subst hkeq; exact hiOk
      · exact hrest k (by omega) hkl
    · intro hall
      exact ⟨hall i (Nat.le_refl i) hilt, fun k hik hkl => hall k (by omega) hkl⟩

def validatePeerLabelsSpec (peerLabels : Array types.LabelBuf 6#usize) (count : Std.U8) :
    Verdict Unit :=
  if count.val > 6 then .error .RenderBudgetExceeded
  else if peerLabelsOk peerLabels count.val 0 then .ok ()
  else .error .LabelInvalid

def validateRenderInputsSpec (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize) : Verdict Bool :=
  if view.guide_peer_count.val > 6 then .error .RenderBudgetExceeded
  else if view.caller_is_guest && (view.guide_peer_count != 0#u8 || view.peers_truncated) then
    .error .RenderBudgetExceeded
  else if !validateLabelBool callerLabel then .error .LabelInvalid
  else
    let hasEsc :=
      if view.caller_is_guest then view.gateway != types.NO_SEAT
      else view.supervisor != types.NO_SEAT
    if hasEsc && !validateLabelBool escalationLabel then .error .LabelInvalid
    else if !view.caller_is_guest && !peerLabelsOk peerLabels view.guide_peer_count.val 0 then
      .error .LabelInvalid
    else .ok hasEsc

/-! ### Fixed Canonical Guide Template Bytes & Buffer Model -/

def headerBytesList : List Std.U8 :=
  [35#u8, 35#u8, 32#u8, 70#u8, 108#u8, 101#u8, 101#u8, 116#u8, 32#u8, 83#u8,
   117#u8, 114#u8, 114#u8, 111#u8, 117#u8, 110#u8, 100#u8, 105#u8, 110#u8,
   103#u8, 115#u8, 10#u8]

def prefixMeList : List Std.U8 :=
  [77#u8, 101#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8]

def prefixSupervisorList : List Std.U8 :=
  [83#u8, 117#u8, 112#u8, 101#u8, 114#u8, 118#u8, 105#u8, 115#u8, 111#u8, 114#u8, 32#u8, 32#u8]

def prefixGatewayList : List Std.U8 :=
  [71#u8, 97#u8, 116#u8, 101#u8, 119#u8, 97#u8, 121#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8]

def prefixPeersList : List Std.U8 :=
  [80#u8, 101#u8, 101#u8, 114#u8, 115#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8, 32#u8]

def suffixMoreList : List Std.U8 :=
  [44#u8, 32#u8, 43#u8, 109#u8, 111#u8, 114#u8, 101#u8]

theorem header_bytes_val : render.HEADER_BYTES.val = headerBytesList := by
  unfold render.HEADER_BYTES headerBytesList
  simp [Array.make_val]

theorem prefix_me_val : render.PREFIX_ME.val = prefixMeList := by
  unfold render.PREFIX_ME prefixMeList
  simp [Array.make_val]

theorem prefix_supervisor_val : render.PREFIX_SUPERVISOR.val = prefixSupervisorList := by
  unfold render.PREFIX_SUPERVISOR prefixSupervisorList
  simp [Array.make_val]

theorem prefix_gateway_val : render.PREFIX_GATEWAY.val = prefixGatewayList := by
  unfold render.PREFIX_GATEWAY prefixGatewayList
  simp [Array.make_val]

theorem prefix_peers_val : render.PREFIX_PEERS.val = prefixPeersList := by
  unfold render.PREFIX_PEERS prefixPeersList
  simp [Array.make_val]

theorem suffix_more_val : render.SUFFIX_MORE.val = suffixMoreList := by
  unfold render.SUFFIX_MORE suffixMoreList
  simp [Array.make_val]

def labelBytes (label : types.LabelBuf) : List Std.U8 :=
  label.bytes.val.take label.len.val

def peerListBytesAux (peerLabels : Array types.LabelBuf 6#usize) (i limit : Nat) : List Std.U8 :=
  if h : i < limit then
    let sep := if i > 0 then [44#u8, 32#u8] else []
    sep ++ labelBytes (arrGet peerLabels i) ++ peerListBytesAux peerLabels (i + 1) limit
  else []
termination_by limit - i

def peerListBytes (peerLabels : Array types.LabelBuf 6#usize) (count : Nat) : List Std.U8 :=
  peerListBytesAux peerLabels 0 (min count 6)

def guideTemplateBytes (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize) : List Std.U8 :=
  let hasEsc :=
    if view.caller_is_guest then view.gateway != types.NO_SEAT
    else view.supervisor != types.NO_SEAT
  let base := headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8]
  let withEsc :=
    if hasEsc then
      base ++ (if view.caller_is_guest then prefixGatewayList else prefixSupervisorList) ++
        labelBytes escalationLabel ++ [10#u8]
    else base
  if view.caller_is_guest then withEsc
  else if view.guide_peer_count.val > 0 then
    withEsc ++ prefixPeersList ++ peerListBytes peerLabels view.guide_peer_count.val ++
      (if view.peers_truncated then suffixMoreList else []) ++ [10#u8]
  else withEsc

def copyFromList (a : Array Std.U8 1024#usize) (start : Nat) (src : List Std.U8) (i : Nat) :
    Array Std.U8 1024#usize :=
  if h : i < src.length then
    let a' := a.set (pack (start + i)) (src[i]'h)
    copyFromList a' start src (i + 1)
  else a
termination_by src.length - i

private theorem copyFromList_arrGet (start : Nat) (src : List Std.U8)
    (hfit : start + src.length ≤ 1024) :
    ∀ rem i (a : Array Std.U8 1024#usize),
      i + rem = src.length →
      ∀ j, j < 1024 →
        arrGet (copyFromList a start src i) j =
          if hj : start + i ≤ j ∧ j < start + src.length then
            src[j - start]'(by omega)
          else arrGet a j := by
  intro rem
  induction rem with
  | zero =>
    intro i a hi j _
    have hge : ¬ i < src.length := by omega
    unfold copyFromList
    simp only [hge, ↓reduceDIte]
    have hno : ¬ (start + i ≤ j ∧ j < start + src.length) := by omega
    simp only [hno, ↓reduceDIte]
  | succ r ih =>
    intro i a hi j hj1024
    have hilt : i < src.length := by omega
    unfold copyFromList
    simp only [hilt, ↓reduceDIte]
    rw [ih (i + 1) _ (by omega) j hj1024]
    have hp : (pack (ty := .Usize) (start + i)).val = start + i :=
      pack_usize_val (by omega)
    by_cases hgt : start + (i + 1) ≤ j ∧ j < start + src.length
    · have hge : start + i ≤ j ∧ j < start + src.length := by omega
      rw [dite_eq_left hgt, dite_eq_left hge]
    · rw [dite_eq_right hgt]
      by_cases heq : j = start + i
      · subst heq
        have hge : start + i ≤ start + i ∧ start + i < start + src.length := by omega
        rw [dite_eq_left hge]
        have hset := arrGet_set_eq a (pack (start + i)) (src[i]'hilt) (by simp [hp]; omega)
        rw [hp] at hset
        rw [hset]
        congr 1
        omega
      · have hno : ¬ (start + i ≤ j ∧ j < start + src.length) := by omega
        rw [dite_eq_right hno]
        exact arrGet_set_ne a (pack (start + i)) j (src[i]'hilt) (by rw [hp]; exact heq)

theorem copyFromList_take (a : Array Std.U8 1024#usize) (bs src : List Std.U8)
    (htake : a.val.take bs.length = bs) (hfit : bs.length + src.length ≤ 1024) :
    (copyFromList a bs.length src 0).val.take (bs.length + src.length) = bs ++ src := by
  have hlenA : (copyFromList a bs.length src 0).val.length = 1024 := by simp
  have hlenL : ((copyFromList a bs.length src 0).val.take (bs.length + src.length)).length =
      (bs ++ src).length := by
    rw [List.length_take, hlenA, List.length_append]
    omega
  apply List.ext_getElem hlenL
  intro j hj1 hj2
  rw [List.getElem_take]
  have hj1024 : j < 1024 := by
    rw [List.length_append] at hj2; omega
  have hjLen : j < (copyFromList a bs.length src 0).val.length := by
    rw [hlenA]; exact hj1024
  rw [← arrGet_eq_getElem _ j hjLen]
  rw [copyFromList_arrGet bs.length src hfit src.length 0 a (by omega) j hj1024]
  by_cases hlt : j < bs.length
  · have hno : ¬ (bs.length + 0 ≤ j ∧ j < bs.length + src.length) := by omega
    rw [dite_eq_right hno]
    rw [List.getElem_append_left hlt]
    have ha : a.val.length = 1024 := by simp
    have hja : j < a.val.length := by omega
    rw [arrGet_eq_getElem a j hja]
    have hjtake : j < (a.val.take bs.length).length := by rw [htake]; exact hlt
    have heq := List.getElem_take (xs := a.val) (j := bs.length) (i := j) (h := hjtake)
    rw [← heq]
    simp only [htake]
  · have hge : bs.length + 0 ≤ j ∧ j < bs.length + src.length := by
      rw [List.length_append] at hj2; omega
    rw [dite_eq_left hge]
    rw [List.getElem_append_right (by omega)]

def BufMatches (out : types.RenderedGuide) (bs : List Std.U8) (pc : Std.U8) : Prop :=
  out.len.val = bs.length ∧ bs.length ≤ 1024 ∧ out.peer_count = pc ∧
  out.buf.val.take bs.length = bs

def pushByteSpec (dst : types.RenderedGuide) (b : Std.U8) : types.RenderedGuide :=
  if dst.len.val < 1024 then
    { dst with buf := dst.buf.set (UScalar.cast .Usize dst.len) b, len := pack (dst.len.val + 1) }
  else dst

def pushHeaderSpec (dst : types.RenderedGuide) : types.RenderedGuide :=
  if dst.len.val + 22 ≤ 1024 then
    { dst with
      buf := copyFromList dst.buf dst.len.val headerBytesList 0,
      len := pack (dst.len.val + 22) }
  else dst

def pushPrefix12Spec (dst : types.RenderedGuide) (src : Array Std.U8 12#usize) : types.RenderedGuide :=
  if dst.len.val + 12 ≤ 1024 then
    { dst with
      buf := copyFromList dst.buf dst.len.val src.val 0,
      len := pack (dst.len.val + 12) }
  else dst

def pushMoreSuffixSpec (dst : types.RenderedGuide) : types.RenderedGuide :=
  if dst.len.val + 7 ≤ 1024 then
    { dst with
      buf := copyFromList dst.buf dst.len.val suffixMoreList 0,
      len := pack (dst.len.val + 7) }
  else dst

def pushLabelSpec (dst : types.RenderedGuide) (label : types.LabelBuf) : types.RenderedGuide :=
  if label.len.val ≤ 64 ∧ dst.len.val + label.len.val ≤ 1024 then
    { dst with
      buf := copyFromList dst.buf dst.len.val (labelBytes label) 0,
      len := pack (dst.len.val + label.len.val) }
  else dst

def pushPeerListSpec (dst : types.RenderedGuide) (peerLabels : Array types.LabelBuf 6#usize)
    (limit i : Nat) : types.RenderedGuide :=
  if h : i < limit then
    let dst1 := if i > 0 then pushByteSpec (pushByteSpec dst 44#u8) 32#u8 else dst
    let dst2 := pushLabelSpec dst1 (arrGet peerLabels i)
    pushPeerListSpec dst2 peerLabels limit (i + 1)
  else dst
termination_by limit - i

def renderGuideBlockSpec (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize) : Verdict types.RenderedGuide :=
  match validateRenderInputsSpec view callerLabel escalationLabel peerLabels with
  | .error e => .error e
  | .ok hasEsc =>
    let out0 : types.RenderedGuide :=
      { buf := Array.repeat 1024#usize 0#u8, len := 0#u16, peer_count := view.guide_peer_count }
    let out1 := pushHeaderSpec out0
    let out2 := pushPrefix12Spec out1 render.PREFIX_ME
    let out3 := pushLabelSpec out2 callerLabel
    let out4 := pushByteSpec out3 10#u8
    let out5 :=
      if hasEsc then
        let out5a :=
          if view.caller_is_guest then pushPrefix12Spec out4 render.PREFIX_GATEWAY
          else pushPrefix12Spec out4 render.PREFIX_SUPERVISOR
        let out5b := pushLabelSpec out5a escalationLabel
        pushByteSpec out5b 10#u8
      else out4
    if view.caller_is_guest then .ok out5
    else if view.guide_peer_count.val > 0 then
      let out6 := pushPrefix12Spec out5 render.PREFIX_PEERS
      let out7 := pushPeerListSpec out6 peerLabels (min view.guide_peer_count.val 6) 0
      let out8 := if view.peers_truncated then pushMoreSuffixSpec out7 else out7
      .ok (pushByteSpec out8 10#u8)
    else .ok out5

theorem bufMatches_pushByte {out : types.RenderedGuide} {bs : List Std.U8} {pc : Std.U8} (b : Std.U8)
    (hm : BufMatches out bs pc) (hfit : bs.length + 1 ≤ 1024) :
    BufMatches (pushByteSpec out b) (bs ++ [b]) pc := by
  obtain ⟨hlen, _, hpc, htake⟩ := hm
  unfold pushByteSpec
  have hlt : out.len.val < 1024 := by omega
  simp only [hlt, ↓reduceIte]
  refine ⟨?_, ?_, hpc, ?_⟩
  · rw [pack_u16_val (by omega), hlen, List.length_append, List.length_singleton]
  · rw [List.length_append, List.length_singleton]; exact hfit
  · have hcopy := copyFromList_take out.buf bs [b] htake (by simpa using hfit)
    have hEq : out.buf.set (UScalar.cast .Usize out.len) b = copyFromList out.buf bs.length [b] 0 := by
      unfold copyFromList
      simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte]
      unfold copyFromList
      simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceDIte]
      have hidx : UScalar.cast .Usize out.len = pack (bs.length + 0) := by
        apply UScalar.eq_of_val_eq
        rw [U16.cast_Usize_val_eq, pack_usize_val (by omega), hlen]
        omega
      rw [hidx]
      rfl
    rw [hEq, List.length_append, List.length_singleton]
    exact hcopy

theorem bufMatches_pushHeader {out : types.RenderedGuide} {bs : List Std.U8} {pc : Std.U8}
    (hm : BufMatches out bs pc) (hfit : bs.length + 22 ≤ 1024) :
    BufMatches (pushHeaderSpec out) (bs ++ headerBytesList) pc := by
  obtain ⟨hlen, _, hpc, htake⟩ := hm
  unfold pushHeaderSpec
  have hcond : out.len.val + 22 ≤ 1024 := by omega
  simp only [hcond, ↓reduceIte]
  have h22 : headerBytesList.length = 22 := by decide
  refine ⟨?_, ?_, hpc, ?_⟩
  · rw [pack_u16_val (by omega), hlen, List.length_append, h22]
  · rw [List.length_append, h22]; exact hfit
  · rw [hlen, List.length_append]
    exact copyFromList_take out.buf bs headerBytesList htake (by rw [h22]; exact hfit)

theorem bufMatches_pushPrefix12 {out : types.RenderedGuide} {bs : List Std.U8} {pc : Std.U8}
    (src : Array Std.U8 12#usize)
    (hm : BufMatches out bs pc) (hfit : bs.length + 12 ≤ 1024) :
    BufMatches (pushPrefix12Spec out src) (bs ++ src.val) pc := by
  obtain ⟨hlen, _, hpc, htake⟩ := hm
  unfold pushPrefix12Spec
  have hcond : out.len.val + 12 ≤ 1024 := by omega
  simp only [hcond, ↓reduceIte]
  have h12 : src.val.length = 12 := by simp
  refine ⟨?_, ?_, hpc, ?_⟩
  · rw [pack_u16_val (by omega), hlen, List.length_append, h12]
  · rw [List.length_append, h12]; exact hfit
  · rw [hlen, List.length_append]
    exact copyFromList_take out.buf bs src.val htake (by rw [h12]; exact hfit)

theorem bufMatches_pushMoreSuffix {out : types.RenderedGuide} {bs : List Std.U8} {pc : Std.U8}
    (hm : BufMatches out bs pc) (hfit : bs.length + 7 ≤ 1024) :
    BufMatches (pushMoreSuffixSpec out) (bs ++ suffixMoreList) pc := by
  obtain ⟨hlen, _, hpc, htake⟩ := hm
  unfold pushMoreSuffixSpec
  have hcond : out.len.val + 7 ≤ 1024 := by omega
  simp only [hcond, ↓reduceIte]
  have h7 : suffixMoreList.length = 7 := by decide
  refine ⟨?_, ?_, hpc, ?_⟩
  · rw [pack_u16_val (by omega), hlen, List.length_append, h7]
  · rw [List.length_append, h7]; exact hfit
  · rw [hlen, List.length_append]
    exact copyFromList_take out.buf bs suffixMoreList htake (by rw [h7]; exact hfit)

theorem labelBytes_length {lb : types.LabelBuf} (h64 : lb.len.val ≤ 64) :
    (labelBytes lb).length = lb.len.val := by
  unfold labelBytes
  have h : lb.bytes.val.length = 64 := by simp
  rw [List.length_take, h]
  omega

theorem bufMatches_pushLabel {out : types.RenderedGuide} {bs : List Std.U8} {pc : Std.U8}
    (lb : types.LabelBuf) (h64 : lb.len.val ≤ 64)
    (hm : BufMatches out bs pc) (hfit : bs.length + lb.len.val ≤ 1024) :
    BufMatches (pushLabelSpec out lb) (bs ++ labelBytes lb) pc := by
  obtain ⟨hlen, _, hpc, htake⟩ := hm
  unfold pushLabelSpec
  have hcond : lb.len.val ≤ 64 ∧ out.len.val + lb.len.val ≤ 1024 := ⟨h64, by omega⟩
  rw [ite_eq_left hcond]
  have hlbl := labelBytes_length h64
  refine ⟨?_, ?_, hpc, ?_⟩
  · rw [pack_u16_val (by omega), hlen, List.length_append, hlbl]
  · rw [List.length_append, hlbl]; exact hfit
  · rw [hlen, List.length_append]
    exact copyFromList_take out.buf bs (labelBytes lb) htake (by rw [hlbl]; exact hfit)

theorem peerListBytesAux_length (peerLabels : Array types.LabelBuf 6#usize) (limit : Nat) :
    ∀ rem i, i + rem = limit →
      (∀ k, i ≤ k → k < limit → (arrGet peerLabels k).len.val ≤ 64) →
      (peerListBytesAux peerLabels i limit).length ≤
        rem * 64 + (if i = 0 then rem - 1 else rem) * 2 := by
  intro rem
  induction rem with
  | zero =>
    intro i hi _
    have hge : ¬ i < limit := by omega
    unfold peerListBytesAux
    simp [hge]
  | succ r ih =>
    intro i hi hlen
    have hilt : i < limit := by omega
    conv_lhs => unfold peerListBytesAux
    simp only [hilt, ↓reduceDIte, List.length_append]
    have hlbl : (labelBytes (arrGet peerLabels i)).length ≤ 64 := by
      rw [labelBytes_length (hlen i (Nat.le_refl i) hilt)]
      exact hlen i (Nat.le_refl i) hilt
    have htail := ih (i + 1) (by omega) (fun k hik hkl => hlen k (by omega) hkl)
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.lt_irrefl, Nat.zero_add, ↓reduceIte, List.length_nil]
      simp only [Nat.zero_add, one_ne_zero, ↓reduceIte] at htail
      omega
    · have hipos : i > 0 := by omega
      simp only [hipos, hi0, ↓reduceIte, List.length_cons, List.length_nil]
      have hsucc : i + 1 ≠ 0 := by omega
      simp only [hsucc, ↓reduceIte] at htail
      omega

theorem bufMatches_pushPeerListAux (peerLabels : Array types.LabelBuf 6#usize) (limit : Nat)
    (pc : Std.U8) :
    ∀ rem i (out : types.RenderedGuide) (bs : List Std.U8),
      i + rem = limit →
      (∀ k, i ≤ k → k < limit → (arrGet peerLabels k).len.val ≤ 64) →
      BufMatches out bs pc →
      bs.length + (peerListBytesAux peerLabels i limit).length ≤ 1024 →
      BufMatches (pushPeerListSpec out peerLabels limit i)
        (bs ++ peerListBytesAux peerLabels i limit) pc := by
  intro rem
  induction rem with
  | zero =>
    intro i out bs hi _ hm _
    have hge : ¬ i < limit := by omega
    unfold pushPeerListSpec peerListBytesAux
    simp only [hge, ↓reduceDIte, List.append_nil]
    exact hm
  | succ r ih =>
    intro i out bs hi hlen hm hfit
    have hilt : i < limit := by omega
    have hpstep : pushPeerListSpec out peerLabels limit i =
        pushPeerListSpec
          (pushLabelSpec (if i > 0 then pushByteSpec (pushByteSpec out 44#u8) 32#u8 else out)
            (arrGet peerLabels i))
          peerLabels limit (i + 1) := by
      conv_lhs => unfold pushPeerListSpec
      rw [dite_eq_left hilt]
    rw [hpstep]
    have haux : peerListBytesAux peerLabels i limit =
        (if i > 0 then [44#u8, 32#u8] else []) ++ labelBytes (arrGet peerLabels i) ++
          peerListBytesAux peerLabels (i + 1) limit := by
      conv_lhs => unfold peerListBytesAux
      rw [dite_eq_left hilt]
    rw [haux] at hfit ⊢
    simp only [List.length_append] at hfit
    have hlb64 := hlen i (Nat.le_refl i) hilt
    have hlbl := labelBytes_length hlb64
    rw [hlbl] at hfit
    by_cases hipos : i > 0
    · simp only [hipos, ↓reduceIte, List.length_cons, List.length_nil] at hfit
      simp only [hipos, ↓reduceIte]
      have hm1 := bufMatches_pushByte 44#u8 hm (by omega)
      have hm2 := bufMatches_pushByte 32#u8 hm1
        (by simp only [List.length_append, List.length_singleton]; omega)
      have hm3 := bufMatches_pushLabel (arrGet peerLabels i) hlb64 hm2
        (by simp only [List.length_append, List.length_singleton]; omega)
      have htail := ih (i + 1) _ _ (by omega)
        (fun k hik hkl => hlen k (by omega) hkl) hm3
        (by simp only [List.length_append, List.length_singleton, hlbl]; omega)
      simpa [List.append_assoc] using htail
    · simp only [hipos, ↓reduceIte, List.length_nil] at hfit
      simp only [hipos, ↓reduceIte, List.nil_append]
      have hm1 := bufMatches_pushLabel (arrGet peerLabels i) hlb64 hm (by omega)
      have htail := ih (i + 1) _ _ (by omega)
        (fun k hik hkl => hlen k (by omega) hkl) hm1
        (by simp only [List.length_append, hlbl]; omega)
      simpa [List.append_assoc] using htail

theorem renderGuideBlockSpec_ok_props (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (hvalid : validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc) :
    ∃ out, renderGuideBlockSpec view callerLabel escalationLabel peerLabels = .ok out ∧
      BufMatches out (guideTemplateBytes view callerLabel escalationLabel peerLabels) view.guide_peer_count ∧
      out.len.val ≤ 590 ∧
      out.peer_count.val ≤ 6 ∧
      (view.caller_is_guest = true → out.len.val ≤ 176 ∧ out.peer_count = 0#u8) := by
  have hinputs := hvalid
  unfold validateRenderInputsSpec at hinputs
  by_cases hpc6 : view.guide_peer_count.val > 6
  · simp [hpc6] at hinputs
  simp only [hpc6, ↓reduceIte] at hinputs
  by_cases hgbad : (view.caller_is_guest && (view.guide_peer_count != 0#u8 || view.peers_truncated)) = true
  · simp [hgbad] at hinputs
  simp only [hgbad, Bool.false_eq_true, ↓reduceIte] at hinputs
  cases hcl : validateLabelBool callerLabel
  · simp [hcl] at hinputs
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinputs
  have hclV : LabelValid callerLabel := (validateLabelBool_iff_valid callerLabel).mp hcl
  have hcl64 : callerLabel.len.val ≤ 64 := hclV.2.1
  have hclLen := labelBytes_length hcl64
  set hescVal := if view.caller_is_guest then view.gateway != types.NO_SEAT else view.supervisor != types.NO_SEAT
  by_cases hescBad : (hescVal && !validateLabelBool escalationLabel) = true
  · simp [hescBad] at hinputs
  simp only [hescBad, Bool.false_eq_true, ↓reduceIte] at hinputs
  by_cases hpBad : (!view.caller_is_guest && !peerLabelsOk peerLabels view.guide_peer_count.val 0) = true
  · simp [hpBad] at hinputs
  simp only [hpBad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hinputs
  subst hinputs
  have hescValid : hescVal = true → LabelValid escalationLabel := by
    intro h
    cases hv : validateLabelBool escalationLabel
    · simp [h, hv] at hescBad
    · exact (validateLabelBool_iff_valid escalationLabel).mp hv
  have hpeersValid : view.caller_is_guest = false →
      ∀ k, k < view.guide_peer_count.val → LabelValid (arrGet peerLabels k) := by
    intro hng k hk
    cases hv : peerLabelsOk peerLabels view.guide_peer_count.val 0
    · simp [hng, hv] at hpBad
    · exact ((peerLabelsOk_iff peerLabels view.guide_peer_count.val view.guide_peer_count.val 0
        (by omega)).mp hv) k (Nat.zero_le k) hk
  let out0 : types.RenderedGuide :=
    { buf := Array.repeat 1024#usize 0#u8, len := 0#u16, peer_count := view.guide_peer_count }
  have hm0 : BufMatches out0 [] view.guide_peer_count :=
    ⟨rfl, by simp, rfl, by simp⟩
  have hm1 := bufMatches_pushHeader hm0 (by simp)
  have hm2 := bufMatches_pushPrefix12 render.PREFIX_ME hm1 (by simp [headerBytesList])
  rw [prefix_me_val] at hm2
  have hm3 := bufMatches_pushLabel callerLabel hcl64 hm2 (by simp [headerBytesList, prefixMeList]; omega)
  have hm4 := bufMatches_pushByte 10#u8 hm3 (by simp [headerBytesList, prefixMeList, hclLen]; omega)
  have hbaseLen : ([] ++ headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8]).length ≤ 99 := by
    simp [headerBytesList, prefixMeList, hclLen]; omega
  set out4 := pushByteSpec (pushLabelSpec (pushPrefix12Spec (pushHeaderSpec out0) render.PREFIX_ME) callerLabel) 10#u8
  set baseBs := headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8]
  have hm4' : BufMatches out4 baseBs view.guide_peer_count := by simpa [baseBs] using hm4
  have hbaseLen' : baseBs.length ≤ 99 := by simpa [baseBs] using hbaseLen
  set out5 :=
    if hescVal then
      pushByteSpec
        (pushLabelSpec
          (if view.caller_is_guest then pushPrefix12Spec out4 render.PREFIX_GATEWAY
           else pushPrefix12Spec out4 render.PREFIX_SUPERVISOR)
          escalationLabel)
        10#u8
    else out4
  set withEscBs :=
    if hescVal then
      baseBs ++ (if view.caller_is_guest then prefixGatewayList else prefixSupervisorList) ++
        labelBytes escalationLabel ++ [10#u8]
    else baseBs
  have hm5 : BufMatches out5 withEscBs view.guide_peer_count := by
    by_cases hh : hescVal = true
    · have hel64 : escalationLabel.len.val ≤ 64 := (hescValid hh).2.1
      have helLen := labelBytes_length hel64
      simp only [out5, withEscBs, hh, ↓reduceIte]
      cases view.caller_is_guest
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha := bufMatches_pushPrefix12 render.PREFIX_SUPERVISOR hm4' (by omega)
        rw [prefix_supervisor_val] at ha
        have hb := bufMatches_pushLabel escalationLabel hel64 ha (by simp [prefixSupervisorList]; omega)
        exact bufMatches_pushByte 10#u8 hb (by simp [prefixSupervisorList, helLen]; omega)
      · simp only [↓reduceIte]
        have ha := bufMatches_pushPrefix12 render.PREFIX_GATEWAY hm4' (by omega)
        rw [prefix_gateway_val] at ha
        have hb := bufMatches_pushLabel escalationLabel hel64 ha (by simp [prefixGatewayList]; omega)
        exact bufMatches_pushByte 10#u8 hb (by simp [prefixGatewayList, helLen]; omega)
    · have hhf : hescVal = false := Bool.eq_false_iff.mpr hh
      simpa [out5, withEscBs, hhf] using hm4'
  have hwithEscLen : withEscBs.length ≤ 176 := by
    by_cases hh : hescVal = true
    · have hel64 : escalationLabel.len.val ≤ 64 := (hescValid hh).2.1
      have helLen := labelBytes_length hel64
      simp only [withEscBs, hh, ↓reduceIte]
      cases view.caller_is_guest <;> simp [prefixGatewayList, prefixSupervisorList, helLen] <;> omega
    · have hhf : hescVal = false := Bool.eq_false_iff.mpr hh
      simp only [withEscBs, hhf, Bool.false_eq_true, ↓reduceIte]; omega
  by_cases hcg : view.caller_is_guest = true
  · have hpc0 : view.guide_peer_count = 0#u8 := by
      by_contra hne
      have hbn : (view.guide_peer_count != 0#u8) = true := bne_iff_ne.mpr hne
      simp [hcg, hbn] at hgbad
    refine ⟨out5, ?_, ?_, ?_, ?_, ?_⟩
    · unfold renderGuideBlockSpec
      rw [hvalid]
      dsimp only
      exact ite_eq_left hcg
    · have hgt : guideTemplateBytes view callerLabel escalationLabel peerLabels = withEscBs := by
        unfold guideTemplateBytes
        dsimp only
        exact ite_eq_left hcg
      rw [hgt]
      exact hm5
    · have hl := hm5.1; omega
    · rw [hm5.2.2.1]; omega
    · intro _
      exact ⟨by have hl := hm5.1; omega, by rw [hm5.2.2.1, hpc0]⟩
  · have hcgf : view.caller_is_guest = false := Bool.eq_false_iff.mpr hcg
    by_cases hpos : view.guide_peer_count.val > 0
    · have hmin : min view.guide_peer_count.val 6 = view.guide_peer_count.val := by omega
      have h6 := bufMatches_pushPrefix12 render.PREFIX_PEERS hm5 (by omega)
      rw [prefix_peers_val] at h6
      have hplLen : (peerListBytes peerLabels view.guide_peer_count.val).length ≤ 394 := by
        unfold peerListBytes
        rw [hmin]
        have h := peerListBytesAux_length peerLabels view.guide_peer_count.val
          view.guide_peer_count.val 0 (by omega)
          (fun k _ hk => (hpeersValid hcgf k hk).2.1)
        simp only [↓reduceIte] at h
        omega
      have hplAuxLen : (peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6)).length ≤ 394 := by
        simpa [peerListBytes] using hplLen
      have hp12 : prefixPeersList.length = 12 := by decide
      have h7 := bufMatches_pushPeerListAux peerLabels (min view.guide_peer_count.val 6)
        view.guide_peer_count (min view.guide_peer_count.val 6) 0 _ _ (by omega)
        (fun k _ hk => (hpeersValid hcgf k (by omega)).2.1) h6
        (by simp only [List.length_append, hp12]; omega)
      have h7len : (withEscBs ++ prefixPeersList ++
          peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6)).length ≤ 582 := by
        simp only [List.length_append, hp12]
        omega
      by_cases htr : view.peers_truncated = true
      · have hs7 : suffixMoreList.length = 7 := by decide
        have h8a := bufMatches_pushMoreSuffix h7 (by omega)
        have h8b := bufMatches_pushByte 10#u8 h8a
          (by simp only [List.length_append, hs7]; omega)
        let outFinal := pushByteSpec
          (pushMoreSuffixSpec
            (pushPeerListSpec (pushPrefix12Spec out5 render.PREFIX_PEERS) peerLabels
              (min view.guide_peer_count.val 6) 0))
          10#u8
        refine ⟨outFinal, ?_, ?_, ?_, ?_, fun hf => absurd hf hcg⟩
        · unfold renderGuideBlockSpec
          rw [hvalid]
          dsimp only
          rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_left htr]
        · have hgt : guideTemplateBytes view callerLabel escalationLabel peerLabels =
              withEscBs ++ prefixPeersList ++
                peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6) ++
                suffixMoreList ++ [10#u8] := by
            unfold guideTemplateBytes
            dsimp only
            rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_left htr]
            rfl
          rw [hgt]
          exact h8b
        · have hl := h8b.1
          change outFinal.len.val = _ at hl
          rw [hl, List.length_append, List.length_singleton, List.length_append, hs7]
          omega
        · rw [h8b.2.2.1]; omega
      · have h8 := bufMatches_pushByte 10#u8 h7 (by omega)
        let outFinal := pushByteSpec
          (pushPeerListSpec (pushPrefix12Spec out5 render.PREFIX_PEERS) peerLabels
            (min view.guide_peer_count.val 6) 0)
          10#u8
        refine ⟨outFinal, ?_, ?_, ?_, ?_, fun hf => absurd hf hcg⟩
        · unfold renderGuideBlockSpec
          rw [hvalid]
          dsimp only
          rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_right htr]
        · have hgt : guideTemplateBytes view callerLabel escalationLabel peerLabels =
              withEscBs ++ prefixPeersList ++
                peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6) ++ [10#u8] := by
            unfold guideTemplateBytes
            dsimp only
            rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_right htr, List.append_nil]
            rfl
          rw [hgt]
          exact h8
        · have hl := h8.1
          change outFinal.len.val = _ at hl
          rw [hl, List.length_append, List.length_singleton]
          omega
        · rw [h8.2.2.1]; omega
    · refine ⟨out5, ?_, ?_, ?_, ?_, fun hf => absurd hf hcg⟩
      · unfold renderGuideBlockSpec
        rw [hvalid]
        dsimp only
        rw [ite_eq_right hcg, ite_eq_right hpos]
      · have hgt : guideTemplateBytes view callerLabel escalationLabel peerLabels = withEscBs := by
          unfold guideTemplateBytes
          dsimp only
          rw [ite_eq_right hcg, ite_eq_right hpos]
        rw [hgt]
        exact hm5
      · have hl := hm5.1; omega
      · rw [hm5.2.2.1]; omega

abbrev ByteSafeForGuide (b : Std.U8) : Prop :=
  (32 ≤ b.val ∧ b.val ≤ 126) ∨ b.val = 10

private theorem list_safe_header : ∀ b ∈ headerBytesList, ByteSafeForGuide b := by decide
private theorem list_safe_me : ∀ b ∈ prefixMeList, ByteSafeForGuide b := by decide
private theorem list_safe_sup : ∀ b ∈ prefixSupervisorList, ByteSafeForGuide b := by decide
private theorem list_safe_gw : ∀ b ∈ prefixGatewayList, ByteSafeForGuide b := by decide
private theorem list_safe_peers : ∀ b ∈ prefixPeersList, ByteSafeForGuide b := by decide
private theorem list_safe_more : ∀ b ∈ suffixMoreList, ByteSafeForGuide b := by decide

theorem labelBytes_safe {lb : types.LabelBuf} (hv : LabelValid lb) :
    ∀ b ∈ labelBytes lb, ByteSafeForGuide b := by
  intro b hb
  unfold labelBytes at hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  rw [List.getElem_take]
  have hilt : i < lb.len.val := by
    rw [List.length_take] at hi; omega
  have hib : i < lb.bytes.val.length := by
    have hprop : lb.bytes.val.length = 64 := by simp
    have := hv.2.1
    omega
  rw [← arrGet_eq_getElem lb.bytes i hib]
  have hs := isLabelByte_safe _ (hv.2.2.2.1 i hilt)
  exact Or.inl ⟨hs.1, hs.2.1⟩

theorem peerListBytesAux_safe (peerLabels : Array types.LabelBuf 6#usize) (limit : Nat) :
    ∀ rem i, i + rem = limit →
      (∀ k, i ≤ k → k < limit → LabelValid (arrGet peerLabels k)) →
      ∀ b ∈ peerListBytesAux peerLabels i limit, ByteSafeForGuide b := by
  intro rem
  induction rem with
  | zero =>
    intro i hi _ b hb
    have hge : ¬ i < limit := by omega
    unfold peerListBytesAux at hb
    simp [hge] at hb
  | succ r ih =>
    intro i hi hval b hb
    have hilt : i < limit := by omega
    unfold peerListBytesAux at hb
    simp only [hilt, ↓reduceDIte, List.mem_append] at hb
    rcases hb with (hsep | hlbl) | htail
    · split at hsep
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsep
        rcases hsep with rfl | rfl <;> exact Or.inl (by decide)
      · simp at hsep
    · exact labelBytes_safe (hval i (Nat.le_refl i) hilt) b hlbl
    · exact ih (i + 1) (by omega) (fun k hik hkl => hval k (by omega) hkl) b htail

theorem guideTemplateBytes_safe (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (hvalid : validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc) :
    ∀ b ∈ guideTemplateBytes view callerLabel escalationLabel peerLabels, ByteSafeForGuide b := by
  unfold validateRenderInputsSpec at hvalid
  by_cases hpc6 : view.guide_peer_count.val > 6
  · simp [hpc6] at hvalid
  simp only [hpc6, ↓reduceIte] at hvalid
  by_cases hgbad : (view.caller_is_guest && (view.guide_peer_count != 0#u8 || view.peers_truncated)) = true
  · simp [hgbad] at hvalid
  simp only [hgbad, Bool.false_eq_true, ↓reduceIte] at hvalid
  cases hcl : validateLabelBool callerLabel
  · simp [hcl] at hvalid
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvalid
  have hclV := (validateLabelBool_iff_valid callerLabel).mp hcl
  set hescVal := if view.caller_is_guest then view.gateway != types.NO_SEAT else view.supervisor != types.NO_SEAT
  by_cases hescBad : (hescVal && !validateLabelBool escalationLabel) = true
  · simp [hescBad] at hvalid
  simp only [hescBad, Bool.false_eq_true, ↓reduceIte] at hvalid
  by_cases hpBad : (!view.caller_is_guest && !peerLabelsOk peerLabels view.guide_peer_count.val 0) = true
  · simp [hpBad] at hvalid
  have hescV : hescVal = true → LabelValid escalationLabel := by
    intro h
    cases hv : validateLabelBool escalationLabel
    · simp [h, hv] at hescBad
    · exact (validateLabelBool_iff_valid escalationLabel).mp hv
  have hpeersV : view.caller_is_guest = false →
      ∀ k, k < view.guide_peer_count.val → LabelValid (arrGet peerLabels k) := by
    intro hng k hk
    cases hv : peerLabelsOk peerLabels view.guide_peer_count.val 0
    · simp [hng, hv] at hpBad
    · exact ((peerLabelsOk_iff peerLabels view.guide_peer_count.val view.guide_peer_count.val 0
        (by omega)).mp hv) k (Nat.zero_le k) hk
  set baseBs := headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8]
  have hbase : ∀ b ∈ baseBs, ByteSafeForGuide b := by
    intro b hb
    simp only [baseBs, List.mem_append, List.mem_singleton] at hb
    rcases hb with ((h1 | h2) | h3) | rfl
    · exact list_safe_header b h1
    · exact list_safe_me b h2
    · exact labelBytes_safe hclV b h3
    · exact Or.inr rfl
  set withEscBs :=
    if hescVal then
      baseBs ++ (if view.caller_is_guest then prefixGatewayList else prefixSupervisorList) ++
        labelBytes escalationLabel ++ [10#u8]
    else baseBs
  have hwesc : ∀ b ∈ withEscBs, ByteSafeForGuide b := by
    intro b hb
    by_cases hh : hescVal = true
    · simp only [withEscBs, hh, ↓reduceIte] at hb
      rcases List.mem_append.mp hb with hb1 | h4
      · rcases List.mem_append.mp hb1 with hb2 | h3
        · rcases List.mem_append.mp hb2 with h1 | h2
          · exact hbase b h1
          · by_cases hcg : view.caller_is_guest = true
            · rw [ite_eq_left hcg] at h2; exact list_safe_gw b h2
            · rw [ite_eq_right hcg] at h2; exact list_safe_sup b h2
        · exact labelBytes_safe (hescV hh) b h3
      · simp only [List.mem_singleton] at h4; subst h4; exact Or.inr rfl
    · have hhf : hescVal = false := Bool.eq_false_iff.mpr hh
      simp only [withEscBs, hhf, Bool.false_eq_true, ↓reduceIte] at hb
      exact hbase b hb
  intro b hb
  unfold guideTemplateBytes at hb
  dsimp only at hb
  by_cases hcg : view.caller_is_guest = true
  · rw [ite_eq_left hcg] at hb
    exact hwesc b hb
  · have hcgf : view.caller_is_guest = false := Bool.eq_false_iff.mpr hcg
    rw [ite_eq_right hcg] at hb
    by_cases hpos : view.guide_peer_count.val > 0
    · rw [ite_eq_left hpos] at hb
      rcases List.mem_append.mp hb with hb1 | h5
      · rcases List.mem_append.mp hb1 with hb2 | h4
        · rcases List.mem_append.mp hb2 with hb3 | h3
          · rcases List.mem_append.mp hb3 with h1 | h2
            · exact hwesc b h1
            · exact list_safe_peers b h2
          · unfold peerListBytes at h3
            exact peerListBytesAux_safe peerLabels (min view.guide_peer_count.val 6)
              (min view.guide_peer_count.val 6) 0 (by omega)
              (fun k _ hk => hpeersV hcgf k (by omega)) b h3
        · by_cases htr : view.peers_truncated = true
          · rw [ite_eq_left htr] at h4; exact list_safe_more b h4
          · rw [ite_eq_right htr] at h4; simp at h4
      · simp only [List.mem_singleton] at h5; subst h5; exact Or.inr rfl
    · rw [ite_eq_right hpos] at hb
      exact hwesc b hb

end PulseCore
