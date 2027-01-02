import PulseCore.Refinement

open Aeneas Aeneas.Std Result ControlFlow pulse_core PulseCore PulseCore.Refinement

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace PulseCore.LandlordProofs

attribute [local simp] lift_eq_ok try_branch_ok try_branch_err from_residual_err

/-! ## Constants & Basic Helpers -/

private theorem zero_usize_val' : (0#usize).val = 0 := by simp

@[simp] theorem max_landlords_u8_val : types.MAX_LANDLORDS_U8.val = 64 := by
  unfold types.MAX_LANDLORDS_U8; simp

@[simp] theorem max_contact_bytes_val : types.MAX_CONTACT_BYTES.val = 128 := by
  unfold types.MAX_CONTACT_BYTES; simp

@[simp] theorem no_landlord_val : types.NO_LANDLORD.val = 255 := by
  unfold types.NO_LANDLORD; simp

def prefixLandlordList : List Std.U8 :=
  [76#u8, 97#u8, 110#u8, 100#u8, 108#u8, 111#u8, 114#u8, 100#u8, 32#u8, 32#u8, 32#u8, 32#u8]

theorem prefix_landlord_val : render.PREFIX_LANDLORD.val = prefixLandlordList := by
  unfold render.PREFIX_LANDLORD prefixLandlordList
  simp [Array.make_val]

private theorem list_safe_header : ∀ b ∈ headerBytesList, ByteSafeForGuide b := by decide
private theorem list_safe_me : ∀ b ∈ prefixMeList, ByteSafeForGuide b := by decide
private theorem list_safe_landlord : ∀ b ∈ prefixLandlordList, ByteSafeForGuide b := by decide
private theorem list_safe_sup : ∀ b ∈ prefixSupervisorList, ByteSafeForGuide b := by decide
private theorem list_safe_gw : ∀ b ∈ prefixGatewayList, ByteSafeForGuide b := by decide
private theorem list_safe_peers : ∀ b ∈ prefixPeersList, ByteSafeForGuide b := by decide
private theorem list_safe_more : ∀ b ∈ suffixMoreList, ByteSafeForGuide b := by decide

/-! ## Part 1: `CP-RTE-007` — Contact ASCII Safety (`validate_contact_ascii`) -/

/-- Frozen safe contact byte predicate (`0x20..=0x7E` excluding `( ) ' " ` , \`). -/
def IsSafeContactByte (b : Nat) : Bool :=
  decide (32 ≤ b) && decide (b ≤ 126) &&
    decide (b ≠ 40) && decide (b ≠ 41) && decide (b ≠ 39) &&
    decide (b ≠ 34) && decide (b ≠ 96) && decide (b ≠ 44) && decide (b ≠ 92)

/-- Mathematical validity predicate for bounded trimmed printable-ASCII contact strings. -/
def ContactValid (contact : types.ContactBuf) : Prop :=
  1 ≤ contact.len.val ∧ contact.len.val ≤ 128 ∧
  (arrGet contact.bytes 0).val ≠ 32 ∧
  (arrGet contact.bytes (contact.len.val - 1)).val ≠ 32 ∧
  (∀ i, i < contact.len.val → IsSafeContactByte (arrGet contact.bytes i).val = true)

def contactSliceOk (a : Array Std.U8 128#usize) (len i : Nat) : Bool :=
  if h : i < len then
    IsSafeContactByte (arrGet a i).val && contactSliceOk a len (i + 1)
  else true
termination_by len - i

def validateContactBool (contact : types.ContactBuf) : Bool :=
  decide (1 ≤ contact.len.val) && decide (contact.len.val ≤ 128) &&
    decide ((arrGet contact.bytes 0).val ≠ 32) &&
    decide ((arrGet contact.bytes (contact.len.val - 1)).val ≠ 32) &&
    contactSliceOk contact.bytes contact.len.val 0

def validateContactSpec (contact : types.ContactBuf) : Verdict Unit :=
  if validateContactBool contact then .ok () else .error .ContactInvalid

theorem isSafeContactByte_safe (b : Nat) (h : IsSafeContactByte b = true) :
    32 ≤ b ∧ b ≤ 126 ∧ b ≠ 40 ∧ b ≠ 41 ∧ b ≠ 39 ∧ b ≠ 34 ∧
      b ≠ 96 ∧ b ≠ 44 ∧ b ≠ 92 ∧ b < 128 := by
  unfold IsSafeContactByte at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem contactSliceOk_iff (a : Array Std.U8 128#usize) (len : Nat) :
    ∀ rem i, i + rem = len →
      (contactSliceOk a len i = true ↔
        ∀ k, i ≤ k → k < len → IsSafeContactByte (arrGet a k).val = true) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < len := by omega
    unfold contactSliceOk
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _; omega
  | succ r ih =>
    intro i hi
    have hilt : i < len := by omega
    unfold contactSliceOk
    simp only [hilt, ↓reduceDIte, Bool.and_eq_true]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨hiOk, hrest⟩ k hik hkl
      by_cases hkeq : k = i
      · subst hkeq; exact hiOk
      · exact hrest k (by omega) hkl
    · intro hall
      exact ⟨hall i (Nat.le_refl i) hilt, fun k hik hkl => hall k (by omega) hkl⟩

theorem validateContactBool_iff_valid (contact : types.ContactBuf) :
    validateContactBool contact = true ↔ ContactValid contact := by
  unfold validateContactBool ContactValid
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [contactSliceOk_iff contact.bytes contact.len.val contact.len.val 0 (by omega)]
  constructor
  · rintro ⟨⟨⟨⟨h1, h128⟩, hfirst⟩, hlast⟩, hall⟩
    exact ⟨h1, h128, hfirst, hlast, fun i hi => hall i (Nat.zero_le i) hi⟩
  · rintro ⟨h1, h128, hfirst, hlast, hall⟩
    exact ⟨⟨⟨⟨h1, h128⟩, hfirst⟩, hlast⟩, fun k _ hk => hall k hk⟩

private theorem u8_bne_eq_decide (b : Std.U8) (k : Nat) (hk : k < 256) :
    (b != UScalar.ofNatCore k (by simp [UScalarTy.U8_numBits_eq]; exact hk)) = decide (b.val ≠ k) := by
  by_cases h : b.val = k
  · have heq : b = UScalar.ofNatCore k (by simp [UScalarTy.U8_numBits_eq]; exact hk) :=
      UScalar.eq_of_val_eq (by simp [h])
    simp [heq]
  · have hne : b ≠ UScalar.ofNatCore k (by simp [UScalarTy.U8_numBits_eq]; exact hk) := fun heq =>
      h (by have := UScalar.val_eq_of_eq heq; simpa using this)
    simp [bne_iff_ne.mpr hne, h]

theorem is_safe_contact_byte_eq (b : Std.U8) :
    render.is_safe_contact_byte b = ok (IsSafeContactByte b.val) := by
  unfold render.is_safe_contact_byte IsSafeContactByte
  have hge32 : (b ≥ 32#u8) ↔ 32 ≤ b.val := by rw [ge_iff_le, UScalar.le_equiv]; simp
  have hle126 : (b ≤ 126#u8) ↔ b.val ≤ 126 := by rw [UScalar.le_equiv]; simp
  have hne40 : (b != 40#u8) = decide (b.val ≠ 40) := u8_bne_eq_decide b 40 (by decide)
  have hne41 : (b != 41#u8) = decide (b.val ≠ 41) := u8_bne_eq_decide b 41 (by decide)
  have hne39 : (b != 39#u8) = decide (b.val ≠ 39) := u8_bne_eq_decide b 39 (by decide)
  have hne34 : (b != 34#u8) = decide (b.val ≠ 34) := u8_bne_eq_decide b 34 (by decide)
  have hne96 : (b != 96#u8) = decide (b.val ≠ 96) := u8_bne_eq_decide b 96 (by decide)
  have hne44 : (b != 44#u8) = decide (b.val ≠ 44) := u8_bne_eq_decide b 44 (by decide)
  have hne92 : (b != 92#u8) = decide (b.val ≠ 92) := u8_bne_eq_decide b 92 (by decide)
  by_cases h1 : 32 ≤ b.val
  · simp only [hge32.mpr h1, h1, decide_true, Bool.true_and, ↓reduceIte]
    by_cases h2 : b.val ≤ 126
    · simp only [hle126.mpr h2, h2, decide_true, Bool.true_and, ↓reduceIte,
        hne40, hne41, hne39, hne34, hne96, hne44, hne92]
      cases decide (b.val ≠ 40)
      · simp
      · cases decide (b.val ≠ 41)
        · simp
        · cases decide (b.val ≠ 39)
          · simp
          · cases decide (b.val ≠ 34)
            · simp
            · cases decide (b.val ≠ 96)
              · simp
              · cases decide (b.val ≠ 44) <;> simp
    · simp [hle126, h2]
  · simp [hge32, h1]

theorem validate_contact_ascii_loop_eq (a : Array Std.U8 128#usize) (len : Std.Usize)
    (ok1 : Bool) (i : Std.Usize) (h128 : len.val ≤ 128) (hi : i.val ≤ len.val) :
    render.validate_contact_ascii_loop a len ok1 i =
      ok (ok1 && contactSliceOk a len.val i.val) := by
  let inv : (Bool × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ len.val
  let measure : (Bool × Std.Usize) → Nat := fun (_, idx) => len.val - idx.val
  let spec : (Bool × Std.Usize) → Bool :=
    fun (b, idx) => b && contactSliceOk a len.val idx.val
  unfold render.validate_contact_ascii_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨b, idx⟩ hidx
    unfold render.validate_contact_ascii_loop.body
    by_cases hlt : idx.val < len.val
    · left
      have hlt' : idx < len := UScalar.lt_imp _ _ hlt
      have hidx128 : idx.val < (128#usize).val := by simp; omega
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 :=
        pack_usize_val (by omega)
      simp only [hlt', ↓reduceIte, array_index_usize_ok a idx hidx128, bind_ok,
        is_safe_contact_byte_eq]
      let ok2 : Bool := b && IsSafeContactByte (arrGet a idx.val).val
      have hstep :
          (do
            let ok2' ← if IsSafeContactByte (arrGet a idx.val).val then ok b else ok false
            let i2 ← idx + 1#usize
            ok (cont (β := Bool) (ok2', i2))) =
          ok (cont (β := Bool) (ok2, pack (idx.val + 1))) := by
        rw [hi1]
        dsimp only [ok2]
        cases IsSafeContactByte (arrGet a idx.val).val <;> simp
      refine ⟨(ok2, pack (idx.val + 1)), hstep, ?_, ?_, ?_⟩
      · dsimp only [inv]; omega
      · dsimp only [measure]; omega
      · dsimp only [spec, ok2]
        rw [hi1_val]
        conv_rhs => unfold contactSliceOk
        simp only [hlt, ↓reduceDIte, Bool.and_assoc]
    · right
      have hlt' : ¬ (idx < len) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold contactSliceOk
      simp [hlt]
  · exact hi

theorem validate_contact_ascii_eq (contact : types.ContactBuf) :
    render.validate_contact_ascii contact = liftResult id (validateContactSpec contact) := by
  unfold render.validate_contact_ascii validateContactSpec validateContactBool
  simp only [lift_eq_ok, bind_ok]
  by_cases h0 : contact.len.val = 0
  · have hcast0 : UScalar.cast .Usize contact.len = 0#usize :=
      UScalar.eq_of_val_eq (by rw [U8.cast_Usize_val_eq]; exact h0)
    simp [hcast0, h0, liftResult]
  · have hcastNe : UScalar.cast .Usize contact.len ≠ 0#usize := by
      intro h; have := UScalar.val_eq_of_eq h; rw [U8.cast_Usize_val_eq] at this; exact h0 this
    simp only [hcastNe, ↓reduceIte]
    by_cases hgt : contact.len.val > 128
    · have hgt' : UScalar.cast .Usize contact.len > types.MAX_CONTACT_BYTES := by
        rw [gt_iff_lt, UScalar.lt_equiv, U8.cast_Usize_val_eq, max_contact_bytes_val]; exact hgt
      have hleF : ¬ contact.len.val ≤ 128 := by omega
      simp [hgt', hleF, liftResult]
    · have hgt' : ¬ (UScalar.cast .Usize contact.len > types.MAX_CONTACT_BYTES) := by
        rw [gt_iff_lt, UScalar.lt_equiv, U8.cast_Usize_val_eq, max_contact_bytes_val]; exact hgt
      have h1 : 1 ≤ contact.len.val := by omega
      have h128 : contact.len.val ≤ 128 := by omega
      simp only [hgt', h1, h128, decide_true, Bool.true_and, ↓reduceIte]
      rw [array_index_usize_ok contact.bytes 0#usize (by simp), zero_usize_val', bind_ok]
      by_cases hf : (arrGet contact.bytes 0).val = 32
      · have hf' : arrGet contact.bytes 0 = 32#u8 := UScalar.eq_of_val_eq (by simp [hf])
        simp [hf', liftResult]
      · have hf' : arrGet contact.bytes 0 ≠ 32#u8 := fun heq =>
          hf (by have := UScalar.val_eq_of_eq heq; simpa using this)
        simp only [hf', hf, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
        have hsub : UScalar.cast .Usize contact.len - 1#usize =
            ok (pack (contact.len.val - 1)) := by
          have h := usub_eq_ok (UScalar.cast .Usize contact.len) 1#usize
            (by rw [U8.cast_Usize_val_eq]; simp; omega)
          simpa [U8.cast_Usize_val_eq] using h
        have hsub_val : (pack (ty := .Usize) (contact.len.val - 1)).val = contact.len.val - 1 :=
          pack_usize_val (by omega)
        rw [hsub, bind_ok,
          array_index_usize_ok contact.bytes _ (by simp [hsub_val]; omega), hsub_val, bind_ok]
        by_cases hl : (arrGet contact.bytes (contact.len.val - 1)).val = 32
        · have hl' : arrGet contact.bytes (contact.len.val - 1) = 32#u8 :=
            UScalar.eq_of_val_eq (by simp [hl])
          simp [hl', liftResult]
        · have hl' : arrGet contact.bytes (contact.len.val - 1) ≠ 32#u8 := fun heq =>
            hl (by have := UScalar.val_eq_of_eq heq; simpa using this)
          simp only [hl', hl, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
          rw [validate_contact_ascii_loop_eq contact.bytes _ true 0#usize
            (by rw [U8.cast_Usize_val_eq]; exact h128) (by simp)]
          simp only [U8.cast_Usize_val_eq, zero_usize_val', Bool.true_and, bind_ok]
          cases contactSliceOk contact.bytes contact.len.val 0 <;> simp [liftResult]

/-- `CP-RTE-007`: Total biconditional safe contact ASCII validation. -/
theorem contact_ascii_safe (contact : types.ContactBuf) :
    (render.validate_contact_ascii contact = ok (.Ok ()) ↔ ContactValid contact) ∧
    (¬ ContactValid contact → render.validate_contact_ascii contact = ok (.Err .ContactInvalid)) ∧
    (render.validate_contact_ascii contact = ok (.Ok ()) →
      ∀ i, i < contact.len.val →
        let b := (arrGet contact.bytes i).val
        32 ≤ b ∧ b ≤ 126 ∧ b ≠ 40 ∧ b ≠ 41 ∧ b ≠ 39 ∧ b ≠ 34 ∧
          b ≠ 96 ∧ b ≠ 44 ∧ b ≠ 92 ∧ b < 128) := by
  have hiff : render.validate_contact_ascii contact = ok (.Ok ()) ↔ ContactValid contact := by
    rw [validate_contact_ascii_eq]
    unfold validateContactSpec
    cases hb : validateContactBool contact
    · simp only [Bool.false_eq_true, ↓reduceIte, liftResult, Result.ok.injEq]
      constructor
      · intro h; cases h
      · intro hv
        have := (validateContactBool_iff_valid contact).mpr hv
        rw [hb] at this; cases this
    · simp only [↓reduceIte, liftResult, id_eq, true_iff]
      exact (validateContactBool_iff_valid contact).mp hb
  refine ⟨hiff, ?_, ?_⟩
  · intro hnv
    rw [validate_contact_ascii_eq]
    unfold validateContactSpec
    have hf : validateContactBool contact = false :=
      Bool.eq_false_iff.mpr (fun ht => hnv ((validateContactBool_iff_valid contact).mp ht))
    simp [hf, liftResult]
  · intro hok i hi
    have hv := hiff.mp hok
    exact isSafeContactByte_safe _ (hv.2.2.2.2 i hi)

/-! ## Part 2: `CP-RTE-008` — Guide Rendering with Landlord Line -/

def contactBytes (c : types.ContactBuf) : List Std.U8 :=
  c.bytes.val.take c.len.val

theorem contactBytes_length {c : types.ContactBuf} (h128 : c.len.val ≤ 128) :
    (contactBytes c).length = c.len.val := by
  unfold contactBytes
  have h : c.bytes.val.length = 128 := by simp
  rw [List.length_take, h]
  omega

theorem contactBytes_safe {c : types.ContactBuf} (hv : ContactValid c) :
    ∀ b ∈ contactBytes c, ByteSafeForGuide b := by
  intro b hb
  unfold contactBytes at hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  rw [List.getElem_take]
  have hilt : i < c.len.val := by
    rw [List.length_take] at hi; omega
  have hib : i < c.bytes.val.length := by
    have hprop : c.bytes.val.length = 128 := by simp
    have := hv.2.1
    omega
  rw [← arrGet_eq_getElem c.bytes i hib]
  have hs := isSafeContactByte_safe _ (hv.2.2.2.2 i hilt)
  exact Or.inl ⟨hs.1, hs.2.1⟩

def pushContactSpec (dst : types.RenderedGuide) (c : types.ContactBuf) : types.RenderedGuide :=
  if c.len.val ≤ 128 ∧ dst.len.val + c.len.val ≤ 1024 then
    { dst with
      buf := copyFromList dst.buf dst.len.val (contactBytes c) 0,
      len := pack (dst.len.val + c.len.val) }
  else dst

theorem bufMatches_pushContact {out : types.RenderedGuide} {bs : List Std.U8} {pc : Std.U8}
    (c : types.ContactBuf) (h128 : c.len.val ≤ 128)
    (hm : BufMatches out bs pc) (hfit : bs.length + c.len.val ≤ 1024) :
    BufMatches (pushContactSpec out c) (bs ++ contactBytes c) pc := by
  obtain ⟨hlen, _, hpc, htake⟩ := hm
  unfold pushContactSpec
  have hcond : c.len.val ≤ 128 ∧ out.len.val + c.len.val ≤ 1024 := ⟨h128, by omega⟩
  rw [ite_eq_left hcond]
  have hcl := contactBytes_length h128
  refine ⟨?_, ?_, hpc, ?_⟩
  · rw [pack_u16_val (by omega), hlen, List.length_append, hcl]
  · rw [List.length_append, hcl]; exact hfit
  · rw [hlen, List.length_append]
    exact copyFromList_take out.buf bs (contactBytes c) htake (by rw [hcl]; exact hfit)

theorem push_contact_loop_eq (a : Array Std.U8 1024#usize) (src : Array Std.U8 128#usize)
    (len start i : Std.Usize) (hlen128 : len.val ≤ 128)
    (hfit : start.val + len.val ≤ 1024) (hi : i.val ≤ len.val) :
    render.push_contact_loop a src len start i =
      ok (copyFromList a start.val (src.val.take len.val) i.val) := by
  let inv : (Array Std.U8 1024#usize × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ len.val
  let measure : (Array Std.U8 1024#usize × Std.Usize) → Nat := fun (_, idx) => len.val - idx.val
  let spec : (Array Std.U8 1024#usize × Std.Usize) → Array Std.U8 1024#usize :=
    fun (arr, idx) => copyFromList arr start.val (src.val.take len.val) idx.val
  have htakeLen : (src.val.take len.val).length = len.val := by
    have hp : src.val.length = 128 := by simp
    rw [List.length_take, hp]; omega
  unfold render.push_contact_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨arr, idx⟩ hidx
    unfold render.push_contact_loop.body
    by_cases hlt : idx.val < len.val
    · left
      have hlt' : idx < len := UScalar.lt_imp _ _ hlt
      have hltT : idx.val < (src.val.take len.val).length := by omega
      have hsrc : Array.index_usize src idx = ok ((src.val.take len.val)[idx.val]'hltT) := by
        rw [array_index_usize_ok src idx (by simp; omega)]
        congr 1
        have hidxS : idx.val < src.val.length := by
          have hp : src.val.length = 128 := by simp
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

theorem push_contact_eq (dst : types.RenderedGuide) (contact : types.ContactBuf) :
    render.push_contact dst contact = ok (pushContactSpec dst contact) := by
  unfold render.push_contact pushContactSpec contactBytes
  simp only [lift_eq_ok, bind_ok]
  by_cases h128 : contact.len.val ≤ 128
  · have h128' : UScalar.cast .Usize contact.len ≤ types.MAX_CONTACT_BYTES := by
      rw [UScalar.le_equiv, U8.cast_Usize_val_eq, max_contact_bytes_val]; exact h128
    simp only [h128', h128, true_and, ↓reduceIte]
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
      by_cases hfit : dst.len.val + contact.len.val ≤ 1024
      · have hgeL : pack (ty := .Usize) (1024 - dst.len.val) ≥ UScalar.cast .Usize contact.len := by
          rw [ge_iff_le, UScalar.le_equiv, hsub_val, U8.cast_Usize_val_eq]; omega
        have hadd : UScalar.cast .Usize dst.len + UScalar.cast .Usize contact.len =
            ok (pack (dst.len.val + contact.len.val)) := by
          have h := usize_add_eq (UScalar.cast .Usize dst.len) (UScalar.cast .Usize contact.len)
            (by rw [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq]; omega)
          simpa only [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq] using h
        have hcast : UScalar.cast .U16 (pack (ty := .Usize) (dst.len.val + contact.len.val)) =
            pack (dst.len.val + contact.len.val) := by
          rw [cast_usize_u16_eq_pack _ (by rw [pack_usize_val (by omega)]; omega),
            pack_usize_val (by omega)]
        simp only [hgeL, hfit, ↓reduceIte]
        rw [push_contact_loop_eq dst.buf contact.bytes _ _ 0#usize
          (by rw [U8.cast_Usize_val_eq]; exact h128)
          (by rw [U16.cast_Usize_val_eq, U8.cast_Usize_val_eq]; exact hfit) (by simp)]
        simp [hadd, hcast]
      · have hgeL : ¬ (pack (ty := .Usize) (1024 - dst.len.val) ≥ UScalar.cast .Usize contact.len) := by
          rw [ge_iff_le, UScalar.le_equiv, hsub_val, U8.cast_Usize_val_eq]; omega
        simp [hgeL, hfit]
    · have hle' : ¬ (UScalar.cast .Usize dst.len ≤ types.MAX_GUIDE_BYTES) := by
        rw [UScalar.le_equiv, U16.cast_Usize_val_eq, max_guide_bytes_val]; exact hle
      have hfit : ¬ (dst.len.val + contact.len.val ≤ 1024) := by omega
      simp [hle', hfit]
  · have h128' : ¬ (UScalar.cast .Usize contact.len ≤ types.MAX_CONTACT_BYTES) := by
      rw [UScalar.le_equiv, U8.cast_Usize_val_eq, max_contact_bytes_val]; exact h128
    simp [h128', h128]

def guideWithLandlordTemplateBytes (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (landlordId : types.LabelBuf) (primaryContact : types.ContactBuf) : List Std.U8 :=
  let hasEsc :=
    if view.caller_is_guest then view.gateway != types.NO_SEAT
    else view.supervisor != types.NO_SEAT
  let base :=
    headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8] ++
      prefixLandlordList ++ labelBytes landlordId ++ [32#u8] ++ [40#u8] ++
      contactBytes primaryContact ++ [41#u8] ++ [10#u8]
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

def renderGuideWithLandlordSpec (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (landlordId : types.LabelBuf) (primaryContact : types.ContactBuf) : Verdict types.RenderedGuide :=
  match validateRenderInputsSpec view callerLabel escalationLabel peerLabels with
  | .error e => .error e
  | .ok hasEsc =>
    match validateLabelSpec landlordId with
    | .error e => .error e
    | .ok () =>
      match validateContactSpec primaryContact with
      | .error e => .error e
      | .ok () =>
        let out0 : types.RenderedGuide :=
          { buf := Array.repeat 1024#usize 0#u8, len := 0#u16, peer_count := view.guide_peer_count }
        let out1 := pushHeaderSpec out0
        let out2 := pushPrefix12Spec out1 render.PREFIX_ME
        let out3 := pushLabelSpec out2 callerLabel
        let out4 := pushByteSpec out3 10#u8
        let out4a := pushPrefix12Spec out4 render.PREFIX_LANDLORD
        let out4b := pushLabelSpec out4a landlordId
        let out4c := pushByteSpec out4b 32#u8
        let out4d := pushByteSpec out4c 40#u8
        let out4e := pushContactSpec out4d primaryContact
        let out4f := pushByteSpec out4e 41#u8
        let out4g := pushByteSpec out4f 10#u8
        let out5 :=
          if hasEsc then
            let out5a :=
              if view.caller_is_guest then pushPrefix12Spec out4g render.PREFIX_GATEWAY
              else pushPrefix12Spec out4g render.PREFIX_SUPERVISOR
            let out5b := pushLabelSpec out5a escalationLabel
            pushByteSpec out5b 10#u8
          else out4g
        if view.caller_is_guest then .ok out5
        else if view.guide_peer_count.val > 0 then
          let out6 := pushPrefix12Spec out5 render.PREFIX_PEERS
          let out7 := pushPeerListSpec out6 peerLabels (min view.guide_peer_count.val 6) 0
          let out8 := if view.peers_truncated then pushMoreSuffixSpec out7 else out7
          .ok (pushByteSpec out8 10#u8)
        else .ok out5

theorem render_guide_block_with_landlord_eq (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (landlordId : types.LabelBuf) (primaryContact : types.ContactBuf) :
    render.render_guide_block_with_landlord view callerLabel escalationLabel peerLabels
        landlordId primaryContact =
      liftResult id
        (renderGuideWithLandlordSpec view callerLabel escalationLabel peerLabels
          landlordId primaryContact) := by
  unfold render.render_guide_block_with_landlord renderGuideWithLandlordSpec
  rw [validate_render_inputs_eq]
  cases hv : validateRenderInputsSpec view callerLabel escalationLabel peerLabels with
  | error e => simp [liftResult]
  | ok hasEsc =>
    simp only [liftResult, id_eq, bind_ok, try_branch_ok, validate_label_eq]
    cases hl : validateLabelSpec landlordId with
    | error e => simp
    | ok u1 =>
      cases u1
      simp only [liftResult, id_eq, bind_ok, try_branch_ok, validate_contact_ascii_eq]
      cases hc : validateContactSpec primaryContact with
      | error e => simp
      | ok u2 =>
        cases u2
        simp only [bind_ok, try_branch_ok, push_header_eq,
          push_prefix12_eq, push_label_eq, push_contact_eq, push_byte_eq,
          push_peer_list_eq, push_more_suffix_eq]
        have hgt0 : (view.guide_peer_count > 0#u8) ↔ view.guide_peer_count.val > 0 := by
          rw [gt_iff_lt, UScalar.lt_equiv]; simp
        cases hasEsc <;> cases view.caller_is_guest <;> cases view.peers_truncated <;>
          by_cases hp : view.guide_peer_count.val > 0 <;>
          simp [hgt0, hp]

private theorem renderGuideWithLandlordSpec_ok_props (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (landlordId : types.LabelBuf) (primaryContact : types.ContactBuf)
    (hvalid : validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc)
    (hlValid : LabelValid landlordId) (hcValid : ContactValid primaryContact) :
    ∃ out, renderGuideWithLandlordSpec view callerLabel escalationLabel peerLabels
        landlordId primaryContact = .ok out ∧
      BufMatches out
        (guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
          landlordId primaryContact)
        view.guide_peer_count ∧
      out.len.val ≤ 798 ∧
      out.peer_count.val ≤ 6 ∧
      (view.caller_is_guest = true → out.len.val ≤ 384 ∧ out.peer_count = 0#u8) := by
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
  have hlid64 : landlordId.len.val ≤ 64 := hlValid.2.1
  have hlidLen := labelBytes_length hlid64
  have hct128 : primaryContact.len.val ≤ 128 := hcValid.2.1
  have hctLen := contactBytes_length hct128
  have hlSpec : validateLabelSpec landlordId = .ok () := by
    unfold validateLabelSpec
    rw [(validateLabelBool_iff_valid landlordId).mpr hlValid]; rfl
  have hcSpec : validateContactSpec primaryContact = .ok () := by
    unfold validateContactSpec
    rw [(validateContactBool_iff_valid primaryContact).mpr hcValid]; rfl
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
  have hm4a := bufMatches_pushPrefix12 render.PREFIX_LANDLORD hm4
    (by simp [headerBytesList, prefixMeList, hclLen]; omega)
  rw [prefix_landlord_val] at hm4a
  have hm4b := bufMatches_pushLabel landlordId hlid64 hm4a
    (by simp [headerBytesList, prefixMeList, prefixLandlordList, hclLen]; omega)
  have hm4c := bufMatches_pushByte 32#u8 hm4b
    (by simp [headerBytesList, prefixMeList, prefixLandlordList, hclLen, hlidLen]; omega)
  have hm4d := bufMatches_pushByte 40#u8 hm4c
    (by simp [headerBytesList, prefixMeList, prefixLandlordList, hclLen, hlidLen]; omega)
  have hm4e := bufMatches_pushContact primaryContact hct128 hm4d
    (by simp [headerBytesList, prefixMeList, prefixLandlordList, hclLen, hlidLen]; omega)
  have hm4f := bufMatches_pushByte 41#u8 hm4e
    (by simp [headerBytesList, prefixMeList, prefixLandlordList, hclLen, hlidLen, hctLen]; omega)
  have hm4g := bufMatches_pushByte 10#u8 hm4f
    (by simp [headerBytesList, prefixMeList, prefixLandlordList, hclLen, hlidLen, hctLen]; omega)
  set out4g := pushByteSpec (pushByteSpec (pushContactSpec (pushByteSpec (pushByteSpec
    (pushLabelSpec (pushPrefix12Spec (pushByteSpec (pushLabelSpec (pushPrefix12Spec
      (pushHeaderSpec out0) render.PREFIX_ME) callerLabel) 10#u8) render.PREFIX_LANDLORD)
    landlordId) 32#u8) 40#u8) primaryContact) 41#u8) 10#u8
  set baseBs :=
    headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8] ++
      prefixLandlordList ++ labelBytes landlordId ++ [32#u8] ++ [40#u8] ++
      contactBytes primaryContact ++ [41#u8] ++ [10#u8]
  have hm4g' : BufMatches out4g baseBs view.guide_peer_count := by simpa [baseBs] using hm4g
  have hbaseLen : baseBs.length ≤ 307 := by
    simp only [baseBs, List.length_append, List.length_singleton, hclLen, hlidLen, hctLen]
    have hH : headerBytesList.length = 22 := by decide
    have hM : prefixMeList.length = 12 := by decide
    have hL : prefixLandlordList.length = 12 := by decide
    omega
  set out5 :=
    if hescVal then
      pushByteSpec
        (pushLabelSpec
          (if view.caller_is_guest then pushPrefix12Spec out4g render.PREFIX_GATEWAY
           else pushPrefix12Spec out4g render.PREFIX_SUPERVISOR)
          escalationLabel)
        10#u8
    else out4g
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
        have ha := bufMatches_pushPrefix12 render.PREFIX_SUPERVISOR hm4g' (by omega)
        rw [prefix_supervisor_val] at ha
        have hb := bufMatches_pushLabel escalationLabel hel64 ha (by simp [prefixSupervisorList]; omega)
        exact bufMatches_pushByte 10#u8 hb (by simp [prefixSupervisorList, helLen]; omega)
      · simp only [↓reduceIte]
        have ha := bufMatches_pushPrefix12 render.PREFIX_GATEWAY hm4g' (by omega)
        rw [prefix_gateway_val] at ha
        have hb := bufMatches_pushLabel escalationLabel hel64 ha (by simp [prefixGatewayList]; omega)
        exact bufMatches_pushByte 10#u8 hb (by simp [prefixGatewayList, helLen]; omega)
    · have hhf : hescVal = false := Bool.eq_false_iff.mpr hh
      simpa [out5, withEscBs, hhf] using hm4g'
  have hwithEscLen : withEscBs.length ≤ 384 := by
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
    · unfold renderGuideWithLandlordSpec
      rw [hvalid, hlSpec, hcSpec]
      dsimp only
      exact ite_eq_left hcg
    · have hgt : guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
          landlordId primaryContact = withEscBs := by
        unfold guideWithLandlordTemplateBytes
        dsimp only
        exact ite_eq_left hcg
      rw [hgt]; exact hm5
    · have hl := hm5.1; omega
    · rw [hm5.2.2.1]; omega
    · intro _; exact ⟨by have hl := hm5.1; omega, by rw [hm5.2.2.1, hpc0]⟩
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
          peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6)).length ≤ 790 := by
        simp only [List.length_append, hp12]; omega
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
        · unfold renderGuideWithLandlordSpec
          rw [hvalid, hlSpec, hcSpec]
          dsimp only
          rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_left htr]
        · have hgt : guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
              landlordId primaryContact =
              withEscBs ++ prefixPeersList ++
                peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6) ++
                suffixMoreList ++ [10#u8] := by
            unfold guideWithLandlordTemplateBytes
            dsimp only
            rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_left htr]
            rfl
          rw [hgt]; exact h8b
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
        · unfold renderGuideWithLandlordSpec
          rw [hvalid, hlSpec, hcSpec]
          dsimp only
          rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_right htr]
        · have hgt : guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
              landlordId primaryContact =
              withEscBs ++ prefixPeersList ++
                peerListBytesAux peerLabels 0 (min view.guide_peer_count.val 6) ++ [10#u8] := by
            unfold guideWithLandlordTemplateBytes
            dsimp only
            rw [ite_eq_right hcg, ite_eq_left hpos, ite_eq_right htr, List.append_nil]
            rfl
          rw [hgt]; exact h8
        · have hl := h8.1
          change outFinal.len.val = _ at hl
          rw [hl, List.length_append, List.length_singleton]
          omega
        · rw [h8.2.2.1]; omega
    · refine ⟨out5, ?_, ?_, ?_, ?_, fun hf => absurd hf hcg⟩
      · unfold renderGuideWithLandlordSpec
        rw [hvalid, hlSpec, hcSpec]
        dsimp only
        rw [ite_eq_right hcg, ite_eq_right hpos]
      · have hgt : guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
            landlordId primaryContact = withEscBs := by
          unfold guideWithLandlordTemplateBytes
          dsimp only
          rw [ite_eq_right hcg, ite_eq_right hpos]
        rw [hgt]; exact hm5
      · have hl := hm5.1; omega
      · rw [hm5.2.2.1]; omega

private theorem guideWithLandlordTemplateBytes_safe (view : types.ProjectedView)
    (callerLabel escalationLabel : types.LabelBuf)
    (peerLabels : Array types.LabelBuf 6#usize)
    (landlordId : types.LabelBuf) (primaryContact : types.ContactBuf)
    (hvalid : validateRenderInputsSpec view callerLabel escalationLabel peerLabels = .ok hasEsc)
    (hlValid : LabelValid landlordId) (hcValid : ContactValid primaryContact) :
    ∀ b ∈ guideWithLandlordTemplateBytes view callerLabel escalationLabel peerLabels
      landlordId primaryContact, ByteSafeForGuide b := by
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
  set baseBs :=
    headerBytesList ++ prefixMeList ++ labelBytes callerLabel ++ [10#u8] ++
      prefixLandlordList ++ labelBytes landlordId ++ [32#u8] ++ [40#u8] ++
      contactBytes primaryContact ++ [41#u8] ++ [10#u8]
  have hbase : ∀ b ∈ baseBs, ByteSafeForGuide b := by
    intro b hb
    simp only [baseBs, List.mem_append, List.mem_singleton] at hb
    rcases hb with (((((((((h1 | h2) | h3) | rfl) | h4) | h5) | rfl) | rfl) | h6) | rfl) | rfl
    · exact list_safe_header b h1
    · exact list_safe_me b h2
    · exact labelBytes_safe hclV b h3
    · exact Or.inr rfl
    · exact list_safe_landlord b h4
    · exact labelBytes_safe hlValid b h5
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact contactBytes_safe hcValid b h6
    · exact Or.inl (by decide)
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
  unfold guideWithLandlordTemplateBytes at hb
  dsimp only at hb
  by_cases hcg : view.caller_is_guest = true
  · rw [ite_eq_left hcg] at hb; exact hwesc b hb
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
    · rw [ite_eq_right hpos] at hb; exact hwesc b hb

/-- `CP-RTE-008`: Exact bounded fixed-template guide rendering with `Landlord` line
(`<= 798 <= 1024` bytes, guest `<= 384` bytes, `<= 6` peers, exact error behavior). -/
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
        (∀ b ∈ out.buf.val.take out.len.val, (32 ≤ b.val ∧ b.val ≤ 126) ∨ b.val = 10)) := by
  refine ⟨render_guide_block_with_landlord_eq view callerLabel escalationLabel peerLabels
    landlordId primaryContact, ?_, ?_, ?_, ?_⟩
  · intro e herr
    rw [render_guide_block_with_landlord_eq]
    unfold renderGuideWithLandlordSpec
    rw [herr]; rfl
  · intro hasEsc hvalid hnl
    rw [render_guide_block_with_landlord_eq]
    unfold renderGuideWithLandlordSpec
    rw [hvalid]
    have hf : validateLabelBool landlordId = false :=
      Bool.eq_false_iff.mpr (fun ht => hnl ((validateLabelBool_iff_valid landlordId).mp ht))
    simp [validateLabelSpec, hf, liftResult]
  · intro hasEsc hvalid hl hnc
    rw [render_guide_block_with_landlord_eq]
    unfold renderGuideWithLandlordSpec
    rw [hvalid]
    have hlt : validateLabelBool landlordId = true := (validateLabelBool_iff_valid landlordId).mpr hl
    have hcf : validateContactBool primaryContact = false :=
      Bool.eq_false_iff.mpr (fun ht => hnc ((validateContactBool_iff_valid primaryContact).mp ht))
    simp [validateLabelSpec, validateContactSpec, hlt, hcf, liftResult]
  · intro hasEsc hvalid hl hc
    obtain ⟨out, hout, hm, h798, h6, hguest⟩ :=
      renderGuideWithLandlordSpec_ok_props view callerLabel escalationLabel peerLabels
        landlordId primaryContact hvalid hl hc
    refine ⟨out, ?_, h798, by omega, hm.2.2.1, h6, ?_, hguest, ?_⟩
    · rw [render_guide_block_with_landlord_eq, hout]; rfl
    · rw [hm.1]; exact hm.2.2.2
    · rw [hm.1, hm.2.2.2]
      exact guideWithLandlordTemplateBytes_safe view callerLabel escalationLabel peerLabels
        landlordId primaryContact hvalid hl hc

/-! ## Part 3: `CP-SUP-006` — Hierarchical Landlord Inheritance & Equivariance -/

def walkLandlordSpec (n : Nat) (sup : Array Std.U8 64#usize) (is_guest revoked : Std.U64)
    (lc : Std.U8) (dl : Array Std.U8 64#usize)
    (cur found source status : Std.U8) (steps : Nat) : Std.U8 × Std.U8 × Std.U8 :=
  if h : steps < n then
    let (cur', found', source', status') :=
      if status = 0#u8 then
        let d := arrGet dl cur.val
        if d != types.NO_LANDLORD then
          if d < lc then (cur, d, cur, 1#u8)
          else (cur, found, source, 2#u8)
        else if bitAt is_guest cur.val then
          (cur, found, source, 3#u8)
        else
          let s := arrGet sup cur.val
          if s = types.NO_SEAT then (cur, found, source, 3#u8)
          else if s.val ≥ n then (cur, found, source, 4#u8)
          else if s = cur then (cur, found, source, 5#u8)
          else if bitAt revoked s.val then (cur, found, source, 6#u8)
          else (s, found, source, status)
      else (cur, found, source, status)
    walkLandlordSpec n sup is_guest revoked lc dl cur' found' source' status' (steps + 1)
  else (found, source, status)
termination_by n - steps

def walkLandlordStatusToVerdict (seat found source status : Std.U8) :
    Verdict types.LandlordResolution :=
  if status = 1#u8 then
    .ok { landlord := found, source_seat := source, inherited := (source != seat) }
  else if status = 2#u8 then .error .LandlordUnknown
  else if status = 3#u8 then .error .LandlordMissing
  else if status = 4#u8 then .error .InvalidSupervisor
  else if status = 5#u8 then .error .SelfSupervision
  else if status = 6#u8 then .error .SupervisorNotAuthorized
  else .error .SupervisionCycle

def walkLandlordVerdict (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (seat : Std.U8) : Verdict types.LandlordResolution :=
  if g.seat_count.val = 0 ∨ g.seat_count.val > 64 then .error .SeatCountOutOfBounds
  else if seat.val ≥ g.seat_count.val then .error .CallerUnknown
  else
    let r := walkLandlordSpec g.seat_count.val g.supervisors g.is_guest g.revoked_mask
      lc dl seat types.NO_LANDLORD types.NO_SEAT 0#u8 0
    walkLandlordStatusToVerdict seat r.1 r.2.1 r.2.2

def resolveEffectiveLandlordSpec (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (seat : Std.U8) : Verdict types.LandlordResolution :=
  match checkCallerSpec g seat with
  | .error e => .error e
  | .ok () =>
    if lc.val > 64 then .error .PolicyCorrupt
    else walkLandlordVerdict g lc dl seat

/-- Pure fuel-recursive landlord inheritance specification. -/
def resolveWithFuel (g : types.PolicyGraph) (lc : Std.U8) (dl : Array Std.U8 64#usize)
    (orig : Std.U8) : Nat → Std.U8 → Verdict types.LandlordResolution
  | 0, _ => .error .SupervisionCycle
  | fuel + 1, cur =>
    let d := arrGet dl cur.val
    if d != types.NO_LANDLORD then
      if d < lc then .ok { landlord := d, source_seat := cur, inherited := (cur != orig) }
      else .error .LandlordUnknown
    else if bitAt g.is_guest cur.val then
      .error .LandlordMissing
    else
      let s := arrGet g.supervisors cur.val
      if s = types.NO_SEAT then .error .LandlordMissing
      else if s.val ≥ g.seat_count.val then .error .InvalidSupervisor
      else if s = cur then .error .SelfSupervision
      else if bitAt g.revoked_mask s.val then .error .SupervisorNotAuthorized
      else resolveWithFuel g lc dl orig fuel s

private theorem walkLandlordSpec_preserved (n : Nat) (sup : Array Std.U8 64#usize)
    (is_guest revoked : Std.U64) (lc : Std.U8) (dl : Array Std.U8 64#usize) :
    ∀ rem steps cur found source status, steps + rem = n → status ≠ 0#u8 →
      walkLandlordSpec n sup is_guest revoked lc dl cur found source status steps =
        (found, source, status) := by
  intro rem
  induction rem with
  | zero =>
    intro steps cur found source status hi _
    have hge : ¬ steps < n := by omega
    unfold walkLandlordSpec; simp [hge]
  | succ r ih =>
    intro steps cur found source status hi hne
    have hlt : steps < n := by omega
    unfold walkLandlordSpec
    simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (steps + 1) cur found source status (by omega) hne

theorem walkLandlordSpec_eq_resolveWithFuel (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (orig : Std.U8) :
    ∀ rem steps cur found source, steps + rem = g.seat_count.val →
      let r := walkLandlordSpec g.seat_count.val g.supervisors g.is_guest g.revoked_mask
        lc dl cur found source 0#u8 steps
      walkLandlordStatusToVerdict orig r.1 r.2.1 r.2.2 =
        resolveWithFuel g lc dl orig rem cur := by
  intro rem
  induction rem with
  | zero =>
    intro steps cur found source hi
    have hge : ¬ steps < g.seat_count.val := by omega
    unfold walkLandlordSpec
    simp only [hge, ↓reduceDIte]
    simp [walkLandlordStatusToVerdict, resolveWithFuel]
  | succ r ih =>
    intro steps cur found source hi
    have hlt : steps < g.seat_count.val := by omega
    dsimp only
    unfold walkLandlordSpec resolveWithFuel
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    set d := arrGet dl cur.val
    by_cases hdNo : d != types.NO_LANDLORD
    · simp only [hdNo, ↓reduceIte]
      by_cases hdlc : d < lc
      · simp only [hdlc, ↓reduceIte]
        rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur d cur 1#u8
          (by omega) (by decide)]
        simp [walkLandlordStatusToVerdict]
      · simp only [hdlc, ↓reduceIte]
        rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur found source 2#u8
          (by omega) (by decide)]
        simp [walkLandlordStatusToVerdict]
    · simp only [hdNo, Bool.false_eq_true, ↓reduceIte]
      by_cases hgu : bitAt g.is_guest cur.val = true
      · simp only [hgu, ↓reduceIte]
        rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur found source 3#u8
          (by omega) (by decide)]
        simp [walkLandlordStatusToVerdict]
      · have hng : bitAt g.is_guest cur.val = false := Bool.eq_false_iff.mpr hgu
        simp only [hng, Bool.false_eq_true, ↓reduceIte]
        set s := arrGet g.supervisors cur.val
        by_cases hsNo : s = types.NO_SEAT
        · simp only [hsNo, ↓reduceIte]
          rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur found source 3#u8
            (by omega) (by decide)]
          simp [walkLandlordStatusToVerdict]
        · simp only [hsNo, ↓reduceIte]
          by_cases hsGe : s.val ≥ g.seat_count.val
          · simp only [hsGe, ↓reduceIte]
            rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur found source 4#u8
              (by omega) (by decide)]
            simp [walkLandlordStatusToVerdict]
          · simp only [hsGe, ↓reduceIte]
            by_cases hsSelf : s = cur
            · simp only [hsSelf, ↓reduceIte]
              rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur found source 5#u8
                (by omega) (by decide)]
              simp [walkLandlordStatusToVerdict]
            · simp only [hsSelf, ↓reduceIte]
              by_cases hsRev : bitAt g.revoked_mask s.val = true
              · simp only [hsRev, ↓reduceIte]
                rw [walkLandlordSpec_preserved _ _ _ _ _ _ r (steps + 1) cur found source 6#u8
                  (by omega) (by decide)]
                simp [walkLandlordStatusToVerdict]
              · have hsAct : bitAt g.revoked_mask s.val = false := Bool.eq_false_iff.mpr hsRev
                simp only [hsAct, Bool.false_eq_true, ↓reduceIte]
                exact ih (steps + 1) s found source (by omega)

theorem walk_landlord_loop_eq (seat_count : Std.U8) (sup : Array Std.U8 64#usize)
    (is_guest revoked : Std.U64) (lc : Std.U8) (dl : Array Std.U8 64#usize)
    (cur found source status steps : Std.U8)
    (hsc64 : seat_count.val ≤ 64) (hsteps : steps.val ≤ seat_count.val)
    (hcur : status = 0#u8 → cur.val < seat_count.val) :
    landlord.walk_landlord_loop seat_count sup is_guest revoked lc dl
        cur found source status steps =
      ok (walkLandlordSpec seat_count.val sup is_guest revoked lc dl
        cur found source status steps.val) := by
  let inv : (Std.U8 × Std.U8 × Std.U8 × Std.U8 × Std.U8) → Prop :=
    fun (c, _, _, st, s) => s.val ≤ seat_count.val ∧ (st = 0#u8 → c.val < seat_count.val)
  let measure : (Std.U8 × Std.U8 × Std.U8 × Std.U8 × Std.U8) → Nat :=
    fun (_, _, _, _, s) => seat_count.val - s.val
  let spec : (Std.U8 × Std.U8 × Std.U8 × Std.U8 × Std.U8) → Std.U8 × Std.U8 × Std.U8 :=
    fun (c, f, src, st, s) => walkLandlordSpec seat_count.val sup is_guest revoked lc dl c f src st s.val
  unfold landlord.walk_landlord_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨c, f, src, st, s⟩ ⟨hsle, hclt⟩
    unfold landlord.walk_landlord_loop.body
    by_cases hlt : s.val < seat_count.val
    · left
      have hlt' : s < seat_count := UScalar.lt_imp _ _ hlt
      have hs1 : s + 1#u8 = ok (pack (s.val + 1)) := u8_add_one_eq s (by omega)
      have hs1_val : (pack (ty := .U8) (s.val + 1)).val = s.val + 1 := pack_u8_val (by omega)
      by_cases hst0 : st = 0#u8
      · subst hst0
        have hcLtSc : c.val < seat_count.val := hclt rfl
        have hc64 : (UScalar.cast .Usize c).val < (64#usize).val := by
          rw [U8.cast_Usize_val_eq]; simp; omega
        have hcastC : (UScalar.cast .Usize c).val = c.val := U8.cast_Usize_val_eq c
        have hidxDl : Array.index_usize dl (UScalar.cast .Usize c) = ok (arrGet dl c.val) := by
          rw [array_index_usize_ok dl _ hc64, hcastC]
        have hidxSup : Array.index_usize sup (UScalar.cast .Usize c) = ok (arrGet sup c.val) := by
          rw [array_index_usize_ok sup _ hc64, hcastC]
        simp only [hlt', ↓reduceIte, lift_eq_ok, bind_ok, hidxDl]
        set d := arrGet dl c.val
        have hdEq : arrGet dl c.val = d := rfl
        cases hdNo : (d != types.NO_LANDLORD) with
        | true =>
          simp only [↓reduceIte]
          by_cases hdlc : d < lc
          · refine ⟨(c, d, c, 1#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp [hdlc, hs1]
            · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
            · dsimp only [measure]; rw [hs1_val]; omega
            · dsimp only [spec]; rw [hs1_val]
              conv_rhs => unfold walkLandlordSpec
              simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, hdlc]
          · refine ⟨(c, f, src, 2#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp [hdlc, hs1]
            · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
            · dsimp only [measure]; rw [hs1_val]; omega
            · dsimp only [spec]; rw [hs1_val]
              conv_rhs => unfold walkLandlordSpec
              simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, hdlc]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, has_bit_eq, bind_ok]
          by_cases hgu : bitAt is_guest c.val = true
          · refine ⟨(c, f, src, 3#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp [hgu, hs1]
            · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
            · dsimp only [measure]; rw [hs1_val]; omega
            · dsimp only [spec]; rw [hs1_val]
              conv_rhs => unfold walkLandlordSpec
              simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, Bool.false_eq_true, hgu]
          · have hng : bitAt is_guest c.val = false := Bool.eq_false_iff.mpr hgu
            simp only [hng, Bool.false_eq_true, ↓reduceIte, hidxSup, bind_ok]
            set p := arrGet sup c.val
            have hpEq : arrGet sup c.val = p := rfl
            by_cases hpNo : p = types.NO_SEAT
            · refine ⟨(c, f, src, 3#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
              · simp [hpNo, hs1]
              · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
              · dsimp only [measure]; rw [hs1_val]; omega
              · dsimp only [spec]; rw [hs1_val]
                conv_rhs => unfold walkLandlordSpec
                simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, Bool.false_eq_true, hng, hpEq, hpNo]
            · simp only [hpNo, ↓reduceIte]
              by_cases hpGe : p.val ≥ seat_count.val
              · have hpGe' : p ≥ seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hpGe
                refine ⟨(c, f, src, 4#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
                · simp [hpGe', hs1]
                · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
                · dsimp only [measure]; rw [hs1_val]; omega
                · dsimp only [spec]; rw [hs1_val]
                  conv_rhs => unfold walkLandlordSpec
                  simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, Bool.false_eq_true, hng, hpEq,
                    hpNo, hpGe]
              · have hpGe' : ¬ (p ≥ seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hpGe
                simp only [hpGe', ↓reduceIte]
                by_cases hpSelf : p = c
                · refine ⟨(c, f, src, 5#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
                  · simp [hpSelf, hs1]
                  · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
                  · dsimp only [measure]; rw [hs1_val]; omega
                  · dsimp only [spec]; rw [hs1_val]
                    conv_rhs => unfold walkLandlordSpec
                    simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, Bool.false_eq_true, hng, hpEq,
                      hpNo, hpGe]
                    simp only [hpSelf, ↓reduceIte]
                · simp only [hpSelf, ↓reduceIte]
                  by_cases hpRev : bitAt revoked p.val = true
                  · refine ⟨(c, f, src, 6#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
                    · simp [hpRev, hs1]
                    · exact ⟨by rw [hs1_val]; omega, fun h => by cases h⟩
                    · dsimp only [measure]; rw [hs1_val]; omega
                    · dsimp only [spec]; rw [hs1_val]
                      conv_rhs => unfold walkLandlordSpec
                      simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, Bool.false_eq_true, hng, hpEq,
                        hpNo, hpGe, hpSelf, hpRev]
                  · have hpAct : bitAt revoked p.val = false := Bool.eq_false_iff.mpr hpRev
                    refine ⟨(p, f, src, 0#u8, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
                    · simp [hpAct, hs1]
                    · exact ⟨by rw [hs1_val]; omega, fun _ => by omega⟩
                    · dsimp only [measure]; rw [hs1_val]; omega
                    · dsimp only [spec]; rw [hs1_val]
                      conv_rhs => unfold walkLandlordSpec
                      simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hdNo, Bool.false_eq_true, hng, hpEq,
                        hpNo, hpGe, hpSelf, hpAct]
      · refine ⟨(c, f, src, st, pack (s.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hlt', hst0, hs1]
        · exact ⟨by rw [hs1_val]; omega, fun h => absurd h hst0⟩
        · dsimp only [measure]; rw [hs1_val]; omega
        · dsimp only [spec]; rw [hs1_val]
          conv_rhs => unfold walkLandlordSpec
          simp [hlt, hst0]
    · right
      have hlt' : ¬ (s < seat_count) := by rw [UScalar.lt_equiv]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold walkLandlordSpec
      simp [hlt]
  · exact ⟨hsteps, hcur⟩

theorem walk_landlord_eq (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (seat : Std.U8) :
    landlord.walk_landlord g lc dl seat = liftResult id (walkLandlordVerdict g lc dl seat) := by
  unfold landlord.walk_landlord walkLandlordVerdict
  by_cases h0 : g.seat_count.val = 0
  · have hc0 : g.seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [hc0, liftResult]
  · have hcne : g.seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hcne, h0, false_or, ↓reduceIte]
    by_cases hgt : g.seat_count.val > 64
    · have hgt' : g.seat_count > types.MAX_LANDLORDS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (g.seat_count > types.MAX_LANDLORDS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp only [hgt', hgt, ↓reduceIte]
      by_cases hge : seat.val ≥ g.seat_count.val
      · have hge' : seat ≥ g.seat_count := by rw [ge_iff_le, UScalar.le_equiv]; exact hge
        simp [hge', hge, liftResult]
      · have hge' : ¬ (seat ≥ g.seat_count) := by rw [ge_iff_le, UScalar.le_equiv]; exact hge
        simp only [hge', hge, ↓reduceIte]
        rw [walk_landlord_loop_eq g.seat_count g.supervisors g.is_guest g.revoked_mask
          lc dl seat types.NO_LANDLORD types.NO_SEAT 0#u8 0#u8
          (by omega) (by simp) (fun _ => by omega)]
        have h0v : (0#u8).val = 0 := rfl
        simp only [h0v, bind_ok]
        rcases walkLandlordSpec g.seat_count.val g.supervisors g.is_guest g.revoked_mask
          lc dl seat types.NO_LANDLORD types.NO_SEAT 0#u8 0 with ⟨found, src, status⟩
        change
          (if status = 1#u8 then
            ok (core.result.Result.Ok
              ({ landlord := found, source_seat := src, inherited := src != seat } : types.LandlordResolution))
          else if status = 2#u8 then ok (core.result.Result.Err types.CoreError.LandlordUnknown)
          else if status = 3#u8 then ok (core.result.Result.Err types.CoreError.LandlordMissing)
          else if status = 4#u8 then ok (core.result.Result.Err types.CoreError.InvalidSupervisor)
          else if status = 5#u8 then ok (core.result.Result.Err types.CoreError.SelfSupervision)
          else if status = 6#u8 then ok (core.result.Result.Err types.CoreError.SupervisorNotAuthorized)
          else ok (core.result.Result.Err types.CoreError.SupervisionCycle)) =
          liftResult id
            (if status = 1#u8 then
              .ok ({ landlord := found, source_seat := src, inherited := src != seat } : types.LandlordResolution)
            else if status = 2#u8 then .error .LandlordUnknown
            else if status = 3#u8 then .error .LandlordMissing
            else if status = 4#u8 then .error .InvalidSupervisor
            else if status = 5#u8 then .error .SelfSupervision
            else if status = 6#u8 then .error .SupervisorNotAuthorized
            else .error .SupervisionCycle)
        split_ifs <;> rfl

theorem resolve_effective_landlord_eq (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (seat : Std.U8) :
    landlord.resolve_effective_landlord g lc dl seat =
      liftResult id (resolveEffectiveLandlordSpec g lc dl seat) := by
  unfold landlord.resolve_effective_landlord resolveEffectiveLandlordSpec
  rw [check_caller_eq]
  cases hc : checkCallerSpec g seat with
  | error e => simp [liftResult]
  | ok u =>
    cases u
    simp only [liftResult, id_eq, bind_ok, try_branch_ok]
    by_cases hgt : lc.val > 64
    · have hgt' : lc > types.MAX_LANDLORDS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp [hgt', hgt]
    · have hgt' : ¬ (lc > types.MAX_LANDLORDS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp only [hgt', hgt, ↓reduceIte]
      exact walk_landlord_eq g lc dl seat

theorem resolve_effective_landlord_eq_fuel (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (seat : Std.U8)
    (hact : ActiveSeat g seat.val) (hlc : lc.val ≤ 64) :
    landlord.resolve_effective_landlord g lc dl seat =
      liftResult id (resolveWithFuel g lc dl seat g.seat_count.val seat) := by
  rw [resolve_effective_landlord_eq]
  unfold resolveEffectiveLandlordSpec
  have hcc : checkCallerSpec g seat = .ok () := by
    unfold checkCallerSpec
    have h1 : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by
      have := hact.1; have := hact.2.1; omega
    have h2 : ¬ seat.val ≥ g.seat_count.val := by have := hact.2.2.1; omega
    simp [h1, h2, hact.2.2.2]
  have hlcNot : ¬ lc.val > 64 := by omega
  rw [hcc]
  simp only [hlcNot, ↓reduceIte]
  unfold walkLandlordVerdict
  have h1 : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by
    have := hact.1; have := hact.2.1; omega
  have h2 : ¬ seat.val ≥ g.seat_count.val := by have := hact.2.2.1; omega
  simp only [h1, h2, ↓reduceIte]
  have hwf := walkLandlordSpec_eq_resolveWithFuel g lc dl seat g.seat_count.val 0 seat
    types.NO_LANDLORD types.NO_SEAT (by omega)
  dsimp only at hwf
  rw [hwf]

/-! ### Self-Contained Policy-Validity Extraction for Landlord Walks -/

private structure PolicyWalkProps (g : types.PolicyGraph) : Prop where
  acyclic : WellFormedAcyclic g.seat_count.val g.supervisors
  active_sup : ∀ k, k < g.seat_count.val →
    bitAt g.revoked_mask k = false → bitAt g.is_guest k = false →
    arrGet g.supervisors k ≠ types.NO_SEAT →
    let p := arrGet g.supervisors k
    p.val < g.seat_count.val ∧ p.val ≠ k ∧
    bitAt g.revoked_mask p.val = false ∧ bitAt g.is_guest p.val = false

private theorem checkSupBoundsSpec_preserved' (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i (ec : Std.U8), i + rem = n → ec ≠ 0#u8 →
      checkSupBoundsSpec n sup ec i = ec := by
  intro rem
  induction rem with
  | zero =>
    intro i ec hi _; have hge : ¬ i < n := by omega
    unfold checkSupBoundsSpec; simp [hge]
  | succ r ih =>
    intro i ec hi hne; have hlt : i < n := by omega
    unfold checkSupBoundsSpec; simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (i + 1) ec (by omega) hne

private theorem checkSupBoundsSpec_values' (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i (ec : Std.U8), i + rem = n →
      (ec = 0#u8 ∨ ec = 1#u8 ∨ ec = 2#u8) →
      let r := checkSupBoundsSpec n sup ec i
      r = 0#u8 ∨ r = 1#u8 ∨ r = 2#u8 := by
  intro rem
  induction rem with
  | zero =>
    intro i ec hi hec; have hge : ¬ i < n := by omega
    unfold checkSupBoundsSpec; simp only [hge, ↓reduceDIte]; exact hec
  | succ r ih =>
    intro i ec hi hec; have hlt : i < n := by omega
    unfold checkSupBoundsSpec; simp only [hlt, ↓reduceDIte]
    apply ih (i + 1) _ (by omega); split_ifs <;> simp [hec]

private theorem checkSupBoundsSpec_zero_iff' (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem i, i + rem = n →
      (checkSupBoundsSpec n sup 0#u8 i = 0#u8 →
        ∀ k, i ≤ k → k < n → (parentAt sup k = 255 ∨ parentAt sup k < n) ∧ parentAt sup k ≠ k) := by
  intro rem
  induction rem with
  | zero => intro i hi _ k _ _; omega
  | succ r ih =>
    intro i hi hz
    have hlt : i < n := by omega
    unfold checkSupBoundsSpec at hz
    simp only [hlt, ↓reduceDIte, ↓reduceIte] at hz
    by_cases hinv : (arrGet sup i).val ≠ 255 ∧ (arrGet sup i).val ≥ n
    · rw [ite_eq_left hinv, checkSupBoundsSpec_preserved' n sup r (i + 1) 1#u8 (by omega) (by decide)] at hz
      cases hz
    · rw [ite_eq_right hinv] at hz
      by_cases hself : (arrGet sup i).val = i
      · rw [ite_eq_left hself, checkSupBoundsSpec_preserved' n sup r (i + 1) 2#u8 (by omega) (by decide)] at hz
        cases hz
      · rw [ite_eq_right hself] at hz
        have hrest := ih (i + 1) (by omega) hz
        intro k hik hkn
        by_cases hkeq : k = i
        · subst hkeq; unfold parentAt; exact ⟨by omega, hself⟩
        · exact hrest k (by omega) hkn

private theorem walkToRootSpec_preserved' (n : Nat) (sup : Array Std.U8 64#usize) :
    ∀ rem steps (cur status depth : Std.U8), steps + rem = n → status ≠ 0#u8 →
      walkToRootSpec n sup cur status depth steps = (status, depth) := by
  intro rem
  induction rem with
  | zero =>
    intro steps cur status depth hi _; have hge : ¬ steps < n := by omega
    unfold walkToRootSpec; simp [hge]
  | succ r ih =>
    intro steps cur status depth hi hne; have hlt : steps < n := by omega
    unfold walkToRootSpec; simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (steps + 1) cur status depth (by omega) hne

private theorem parentPow_one_some' (n : Nat) (sup : Array Std.U8 64#usize) (i : Nat)
    (hne : arrGet sup i ≠ types.NO_SEAT) (hlt : (arrGet sup i).val < n) :
    parentPow n sup 1 i = some (arrGet sup i).val := by
  have hnot255 : parentAt sup i ≠ 255 := fun h255 =>
    hne (UScalar.eq_of_val_eq (by rw [no_seat_val]; exact h255))
  have hnot : ¬ (parentAt sup i = 255 ∨ parentAt sup i ≥ n) := by
    have : parentAt sup i = (arrGet sup i).val := rfl
    omega
  unfold parentPow
  simp only [parentPow, hnot, ↓reduceIte]
  rfl

private theorem walkToRootSpec_term (n : Nat) (sup : Array Std.U8 64#usize)
    (hwf : WellFormedSupervision n sup) (hnoself : ∀ i, i < n → parentAt sup i ≠ i) :
    ∀ rem steps (cur depth : Std.U8), steps + rem = n → cur.val < n →
      (walkToRootSpec n sup cur 0#u8 depth steps).1 = 1#u8 →
      parentPow n sup rem cur.val = none := by
  intro rem
  induction rem with
  | zero =>
    intro steps cur depth hi _ hst
    have hge : ¬ steps < n := by omega
    unfold walkToRootSpec at hst; simp [hge] at hst
  | succ r ih =>
    intro steps cur depth hi hcur hst
    have hlt : steps < n := by omega
    unfold walkToRootSpec at hst
    simp only [hlt, ↓reduceDIte, ↓reduceIte] at hst
    set p := arrGet sup cur.val
    by_cases hpNo : p = types.NO_SEAT
    · have hp255 : parentAt sup cur.val = 255 := by
        unfold parentAt; change p.val = 255; rw [hpNo, no_seat_val]
      have h1 : parentPow n sup 1 cur.val = none := by simp [parentPow, hp255]
      have hnone := parentPow_none_add n sup cur.val 1 r h1
      rwa [Nat.add_comm] at hnone
    · have hpNot255 : parentAt sup cur.val ≠ 255 := fun h255 =>
        hpNo (UScalar.eq_of_val_eq (by rw [no_seat_val]; exact h255))
      have hpLt : p.val < n := (hwf.2.2 cur.val hcur).resolve_left hpNot255
      have hpNotGe : ¬ p.val ≥ n := by omega
      have hpNeCur : p ≠ cur := fun heq => hnoself cur.val hcur (UScalar.val_eq_of_eq heq)
      simp only [hpNo, hpNotGe, hpNeCur, ↓reduceIte] at hst
      have hstep : parentPow n sup 1 cur.val = some p.val :=
        parentPow_one_some' n sup cur.val hpNo hpLt
      have hpow := parentPow_add n sup cur.val 1 r p.val hstep
      rw [Nat.add_comm] at hpow
      rw [hpow]
      exact ih (steps + 1) p depth (by omega) hpLt hst

private theorem checkSupAcyclicSpec_err_preserved' (sc : Std.U8) (sup : Array Std.U8 64#usize) :
    ∀ rem i e, i + rem = sc.val →
      checkSupAcyclicSpec sc sup (.error e) i = .error e := by
  intro rem
  induction rem with
  | zero =>
    intro i e hi; have hge : ¬ i < sc.val := by omega
    unfold checkSupAcyclicSpec; simp [hge]
  | succ r ih =>
    intro i e hi; have hlt : i < sc.val := by omega
    unfold checkSupAcyclicSpec; simp only [hlt, ↓reduceDIte]
    exact ih (i + 1) e (by omega)

private theorem checkSupAcyclicSpec_ok_imp (sc : Std.U8) (sup : Array Std.U8 64#usize) :
    ∀ rem i, i + rem = sc.val →
      checkSupAcyclicSpec sc sup (.ok ()) i = .ok () →
      ∀ k, i ≤ k → k < sc.val → ∃ d, walkToRootVerdict sc sup (pack k) = .ok d := by
  intro rem
  induction rem with
  | zero => intro i hi _ k _ _; omega
  | succ r ih =>
    intro i hi hok
    have hlt : i < sc.val := by omega
    unfold checkSupAcyclicSpec at hok
    simp only [hlt, ↓reduceDIte] at hok
    cases hw : walkToRootVerdict sc sup (pack i) with
    | error e =>
      rw [hw] at hok; dsimp only at hok
      rw [checkSupAcyclicSpec_err_preserved' sc sup r (i + 1) e (by omega)] at hok
      cases hok
    | ok d =>
      rw [hw] at hok; dsimp only at hok
      have hrest := ih (i + 1) (by omega) hok
      intro k hik hkn
      by_cases hkeq : k = i
      · subst hkeq; exact ⟨d, hw⟩
      · exact hrest k (by omega) hkn

private theorem guestRulesOk_imp (sc : Std.U8) (sup : Array Std.U8 64#usize)
    (is_guest is_gateway : Std.U64) (obs msg : Array Std.U64 64#usize)
    (gw : Array Std.U8 64#usize) (rev : Std.U64) (n : Nat) :
    ∀ rem i, i + rem = n →
      guestRulesOk sc sup is_guest is_gateway obs msg gw rev n i = true →
      ∀ k, i ≤ k → k < n →
        guestRuleAtBool sc sup is_guest is_gateway obs msg gw rev k = true := by
  intro rem
  induction rem with
  | zero => intro i hi _ k _ _; omega
  | succ r ih =>
    intro i hi hok
    have hlt : i < n := by omega
    unfold guestRulesOk at hok
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hok
    intro k hik hkn
    by_cases hkeq : k = i
    · subst hkeq; exact hok.1
    · exact ih (i + 1) (by omega) hok.2 k (by omega) hkn

private theorem supAuthOk_imp (sup : Array Std.U8 64#usize) (is_guest : Std.U64)
    (obs msg : Array Std.U64 64#usize) (rev : Std.U64) (n : Nat) :
    ∀ rem i, i + rem = n →
      supAuthOk sup is_guest obs msg rev n i = true →
      ∀ k, i ≤ k → k < n → supAuthAtBool sup is_guest obs msg rev k = true := by
  intro rem
  induction rem with
  | zero => intro i hi _ k _ _; omega
  | succ r ih =>
    intro i hi hok
    have hlt : i < n := by omega
    unfold supAuthOk at hok
    simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hok
    intro k hik hkn
    by_cases hkeq : k = i
    · subst hkeq; exact hok.1
    · exact ih (i + 1) (by omega) hok.2 k (by omega) hkn

private theorem validate_policy_walk_props (g : types.PolicyGraph)
    (h : supervision.validate_policy g = ok (.Ok ())) : PolicyWalkProps g := by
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
  cases hgb : grantBoundsOk g.observe_grants g.message_grants invalid g.seat_count.val 0
  · simp [hgb] at hv
  simp only [hgb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
  cases hsup : validateSupervisionSpec g.seat_count g.supervisors with
  | error _ => rw [hsup] at hv; cases hv
  | ok u =>
    cases u
    rw [hsup] at hv; dsimp only at hv
    cases hmo : msgImpliesObsOk g.observe_grants g.message_grants g.seat_count.val 0
    · simp [hmo] at hv
    simp only [hmo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hgr : (g.is_guest &&& g.is_gateway) ≠ 0#u64 ∨
        (!guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
          g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0) = true
    · rw [ite_eq_left hgr] at hv; cases hv
    rw [ite_eq_right hgr] at hv
    have hgrok : guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
        g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0 = true := by
      cases hc : guestRulesOk g.seat_count g.supervisors g.is_guest g.is_gateway
          g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val 0
      · exfalso; exact hgr (Or.inr (by simp [hc]))
      · rfl
    cases hsa : supAuthOk g.supervisors g.is_guest g.observe_grants g.message_grants
        g.revoked_mask g.seat_count.val 0
    · simp [hsa] at hv
    unfold validateSupervisionSpec at hsup
    simp only [hsc, ↓reduceIte] at hsup
    cases hb : checkSupBoundsVerdict g.seat_count g.supervisors with
    | error _ => rw [hb] at hsup; cases hsup
    | ok u2 =>
      cases u2
      rw [hb] at hsup; dsimp only at hsup
      have hbd0 : checkSupBoundsSpec g.seat_count.val g.supervisors 0#u8 0 = 0#u8 := by
        unfold checkSupBoundsVerdict at hb
        simp only [hsc, ↓reduceIte] at hb
        rcases checkSupBoundsSpec_values' g.seat_count.val g.supervisors
            g.seat_count.val 0 0#u8 (by omega) (Or.inl rfl) with h0 | h1 | h2
        · exact h0
        · simp [h1] at hb
        · simp [h2] at hb
      have hallB := checkSupBoundsSpec_zero_iff' g.seat_count.val g.supervisors
        g.seat_count.val 0 (by omega) hbd0
      have hwf : WellFormedSupervision g.seat_count.val g.supervisors :=
        ⟨by omega, by omega, fun i hi => (hallB i (Nat.zero_le i) hi).1⟩
      have hnoself : ∀ i, i < g.seat_count.val → parentAt g.supervisors i ≠ i :=
        fun i hi => (hallB i (Nat.zero_le i) hi).2
      unfold checkSupAcyclicVerdict at hsup
      simp only [hsc, ↓reduceIte] at hsup
      have hallA := checkSupAcyclicSpec_ok_imp g.seat_count g.supervisors
        g.seat_count.val 0 (by omega) hsup
      have hterm : ∀ i, i < g.seat_count.val → parentPow g.seat_count.val g.supervisors g.seat_count.val i = none := by
        intro i hi
        obtain ⟨d, hd⟩ := hallA i (Nat.zero_le i) hi
        have hpi : (pack (ty := .U8) i).val = i := pack_u8_val (by omega)
        unfold walkToRootVerdict at hd
        have hge : ¬ ((pack (ty := .U8) i).val ≥ g.seat_count.val) := by rw [hpi]; omega
        simp only [hsc, hge, ↓reduceIte] at hd
        have hst1 : (walkToRootSpec g.seat_count.val g.supervisors (pack i) 0#u8 0#u8 0).1 = 1#u8 := by
          split at hd
          · assumption
          · split at hd
            · cases hd
            · split at hd <;> cases hd
        have ht := walkToRootSpec_term g.seat_count.val g.supervisors hwf hnoself
          g.seat_count.val 0 (pack i) 0#u8 (by omega) (by rw [hpi]; exact hi) hst1
        rwa [hpi] at ht
      have hacyc : WellFormedAcyclic g.seat_count.val g.supervisors :=
        (wellFormedAcyclic_iff_terminates g.seat_count.val g.supervisors).mpr ⟨hwf, hterm⟩
      have hgrAll := guestRulesOk_imp g.seat_count g.supervisors g.is_guest g.is_gateway
        g.observe_grants g.message_grants g.gateway_target g.revoked_mask g.seat_count.val
        g.seat_count.val 0 (by omega) hgrok
      have hsaAll := supAuthOk_imp g.supervisors g.is_guest g.observe_grants g.message_grants
        g.revoked_mask g.seat_count.val g.seat_count.val 0 (by omega) hsa
      refine ⟨hacyc, ?_⟩
      intro k hk hrev hng hne
      have hbp := hallB k (Nat.zero_le k) hk
      have hpNot255 : (arrGet g.supervisors k).val ≠ 255 := fun h255 =>
        hne (UScalar.eq_of_val_eq (by rw [no_seat_val]; exact h255))
      have hpLt : (arrGet g.supervisors k).val < g.seat_count.val := by
        unfold parentAt at hbp; exact hbp.1.resolve_left hpNot255
      have hpNe : (arrGet g.supervisors k).val ≠ k := hbp.2
      have hkgr := hgrAll k (Nat.zero_le k) hk
      unfold guestRuleAtBool at hkgr
      simp only [Bool.and_eq_true, bne_iff_ne.mpr hne, ↓reduceIte, Bool.not_eq_true'] at hkgr
      have hksa := hsaAll k (Nat.zero_le k) hk
      unfold supAuthAtBool at hksa
      simp only [hrev, hng, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        bne_iff_ne.mpr hne, Bool.and_eq_true, Bool.not_eq_true'] at hksa
      exact ⟨hpLt, hpNe, hksa.1.1, hkgr.1⟩

/-! ### Fuel Monotonicity, Termination, Recursion, and Relevant-Set Equivariance -/

theorem resolveWithFuel_mono (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (orig : Std.U8) :
    ∀ fuel1 fuel2 cur, fuel1 ≤ fuel2 →
      resolveWithFuel g lc dl orig fuel1 cur ≠ .error .SupervisionCycle →
      resolveWithFuel g lc dl orig fuel2 cur = resolveWithFuel g lc dl orig fuel1 cur := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro _ cur _ hne
    exact absurd rfl hne
  | succ f1 ih =>
    intro fuel2 cur hle hne
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      unfold resolveWithFuel at hne ⊢
      by_cases hd : arrGet dl cur.val != types.NO_LANDLORD
      · simp [hd]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        by_cases hgu : bitAt g.is_guest cur.val = true
        · simp [hgu]
        · have hng : bitAt g.is_guest cur.val = false := Bool.eq_false_iff.mpr hgu
          simp only [hng, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          set s := arrGet g.supervisors cur.val
          by_cases h1 : s = types.NO_SEAT
          · simp [h1]
          · simp only [h1, ↓reduceIte] at hne ⊢
            by_cases h2 : s.val ≥ g.seat_count.val
            · simp [h2]
            · simp only [h2, ↓reduceIte] at hne ⊢
              by_cases h3 : s = cur
              · simp [h3]
              · simp only [h3, ↓reduceIte] at hne ⊢
                by_cases h4 : bitAt g.revoked_mask s.val = true
                · simp [h4]
                · have h4f : bitAt g.revoked_mask s.val = false := Bool.eq_false_iff.mpr h4
                  simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hne ⊢
                  exact ih f2 s (by omega) hne

private theorem resolveWithFuel_terminates_of_parentPow (g : types.PolicyGraph)
    (hp : PolicyWalkProps g) (lc : Std.U8) (dl : Array Std.U8 64#usize) (orig : Std.U8) :
    ∀ fuel cur, ActiveSeat g cur.val →
      parentPow g.seat_count.val g.supervisors fuel cur.val = none →
      resolveWithFuel g lc dl orig fuel cur ≠ .error .SupervisionCycle := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur _ hnone
    simp [parentPow] at hnone
  | succ f ih =>
    intro cur hact hnone
    unfold resolveWithFuel
    by_cases hd : arrGet dl cur.val != types.NO_LANDLORD
    · simp only [hd, ↓reduceIte]
      by_cases hlt : arrGet dl cur.val < lc <;> simp [hlt]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases hgu : bitAt g.is_guest cur.val = true
      · simp [hgu]
      · have hng : bitAt g.is_guest cur.val = false := Bool.eq_false_iff.mpr hgu
        simp only [hng, Bool.false_eq_true, ↓reduceIte]
        set s := arrGet g.supervisors cur.val
        by_cases h1 : s = types.NO_SEAT
        · simp [h1]
        · have hsup := hp.active_sup cur.val hact.2.2.1 hact.2.2.2 hng h1
          have hsupLt : s.val < g.seat_count.val := hsup.1
          have h2 : ¬ s.val ≥ g.seat_count.val := by omega
          have h3 : s ≠ cur := fun heq => hsup.2.1 (UScalar.val_eq_of_eq heq)
          have h4 : bitAt g.revoked_mask s.val = false := hsup.2.2.1
          simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
          have hstep : parentPow g.seat_count.val g.supervisors 1 cur.val = some s.val :=
            parentPow_one_some' g.seat_count.val g.supervisors cur.val h1 hsupLt
          have hnone' : parentPow g.seat_count.val g.supervisors f s.val = none := by
            have hadd := parentPow_add g.seat_count.val g.supervisors cur.val 1 f s.val hstep
            rw [Nat.add_comm] at hadd
            rw [← hadd]; exact hnone
          exact ih s ⟨hact.1, hact.2.1, hsup.1, hsup.2.2.1⟩ hnone'

/-- Result-mapping equivariance operator preserving exact errors (`CP-SUP-006`). -/
def mapVerdict (φ σ : Std.U8 → Std.U8) :
    Verdict types.LandlordResolution → Verdict types.LandlordResolution
  | .ok r => .ok { landlord := σ r.landlord, source_seat := φ r.source_seat, inherited := r.inherited }
  | .error e => .error e

def mapCoreRes (φ σ : Std.U8 → Std.U8) :
    core.result.Result types.LandlordResolution types.CoreError →
    core.result.Result types.LandlordResolution types.CoreError
  | .Ok r => .Ok { landlord := σ r.landlord, source_seat := φ r.source_seat, inherited := r.inherited }
  | .Err e => .Err e

def mapResolutionResult (φ σ : Std.U8 → Std.U8)
    (x : Result (core.result.Result types.LandlordResolution types.CoreError)) :
    Result (core.result.Result types.LandlordResolution types.CoreError) := do
  let r ← x
  ok (mapCoreRes φ σ r)

private theorem mapResolutionResult_lift (φ σ : Std.U8 → Std.U8)
    (v : Verdict types.LandlordResolution) :
    mapResolutionResult φ σ (liftResult id v) = liftResult id (mapVerdict φ σ v) := by
  cases v <;> simp [liftResult, mapVerdict, mapResolutionResult, mapCoreRes, bind_ok]

/-- Nodes visited along the upward landlord-resolution walk from `s` in `g`.
For a guest seat `s`, only `s` itself belongs to `OnLandlordWalk g s`. -/
inductive OnLandlordWalk (g : types.PolicyGraph) : Std.U8 → Std.U8 → Prop where
  | refl (u : Std.U8) : OnLandlordWalk g u u
  | step {u v : Std.U8} :
      bitAt g.is_guest u.val = false →
      arrGet g.supervisors u.val ≠ types.NO_SEAT →
      (arrGet g.supervisors u.val).val < g.seat_count.val →
      arrGet g.supervisors u.val ≠ u →
      bitAt g.revoked_mask (arrGet g.supervisors u.val).val = false →
      OnLandlordWalk g (arrGet g.supervisors u.val) v →
      OnLandlordWalk g u v

/-- Relevant-set structural correspondence between two valid policies along `s1`'s landlord chain. -/
structure LandlordChainEquiv (g1 g2 : types.PolicyGraph) (lc1 lc2 : Std.U8)
    (dl1 dl2 : Array Std.U8 64#usize) (s1 : Std.U8) (φ σ : Std.U8 → Std.U8) : Prop where
  valid1 : supervision.validate_policy g1 = ok (.Ok ())
  valid2 : supervision.validate_policy g2 = ok (.Ok ())
  lc1_le : lc1.val ≤ 64
  lc2_le : lc2.val ≤ 64
  active1 : ActiveSeat g1 s1.val
  active2 : ActiveSeat g2 (φ s1).val
  in_bounds : ∀ u, OnLandlordWalk g1 s1 u → u.val < g1.seat_count.val → (φ u).val < g2.seat_count.val
  eq_start : ∀ u, OnLandlordWalk g1 s1 u → (φ u = φ s1 ↔ u = s1)
  same_guest : ∀ u, OnLandlordWalk g1 s1 u → bitAt g2.is_guest (φ u).val = bitAt g1.is_guest u.val
  same_revoked : ∀ u, OnLandlordWalk g1 s1 u → bitAt g2.revoked_mask (φ u).val = bitAt g1.revoked_mask u.val
  same_sup : ∀ u, OnLandlordWalk g1 s1 u → bitAt g1.is_guest u.val = false →
    (arrGet g1.supervisors u.val = types.NO_SEAT ↔ arrGet g2.supervisors (φ u).val = types.NO_SEAT) ∧
    (arrGet g1.supervisors u.val ≠ types.NO_SEAT →
      arrGet g2.supervisors (φ u).val = φ (arrGet g1.supervisors u.val))
  same_dl : ∀ u, OnLandlordWalk g1 s1 u →
    (arrGet dl1 u.val = types.NO_LANDLORD ↔ arrGet dl2 (φ u).val = types.NO_LANDLORD) ∧
    (arrGet dl1 u.val ≠ types.NO_LANDLORD →
      arrGet dl2 (φ u).val = σ (arrGet dl1 u.val) ∧
      ((arrGet dl1 u.val).val < lc1.val ↔ (σ (arrGet dl1 u.val)).val < lc2.val))

private theorem onLandlordWalk_trans {g : types.PolicyGraph} {a b c : Std.U8}
    (h1 : OnLandlordWalk g a b) (h2 : OnLandlordWalk g b c) : OnLandlordWalk g a c := by
  induction h1 with
  | refl => exact h2
  | step hng hno hlt hne hrev _ ih =>
    exact OnLandlordWalk.step hng hno hlt hne hrev (ih h2)

private theorem resolveWithFuel_equiv_aux (g1 g2 : types.PolicyGraph) (lc1 lc2 : Std.U8)
    (dl1 dl2 : Array Std.U8 64#usize) (s1 : Std.U8) (φ σ : Std.U8 → Std.U8)
    (heq : LandlordChainEquiv g1 g2 lc1 lc2 dl1 dl2 s1 φ σ)
    (hp1 : PolicyWalkProps g1) (hp2 : PolicyWalkProps g2) :
    ∀ fuel cur, OnLandlordWalk g1 s1 cur → ActiveSeat g1 cur.val → ActiveSeat g2 (φ cur).val →
      resolveWithFuel g1 lc1 dl1 s1 fuel cur ≠ .error .SupervisionCycle →
      resolveWithFuel g2 lc2 dl2 (φ s1) fuel (φ cur) =
        mapVerdict φ σ (resolveWithFuel g1 lc1 dl1 s1 fuel cur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur _ _ _ hne
    exact absurd rfl hne
  | succ f ih =>
    intro cur hwalk hact1 hact2 hne
    unfold resolveWithFuel at hne ⊢
    have hdl := heq.same_dl cur hwalk
    by_cases hd1 : arrGet dl1 cur.val = types.NO_LANDLORD
    · have hd2 : arrGet dl2 (φ cur).val = types.NO_LANDLORD := hdl.1.mp hd1
      simp only [hd1, hd2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hguEq := heq.same_guest cur hwalk
      by_cases hgu1 : bitAt g1.is_guest cur.val = true
      · have hgu2 : bitAt g2.is_guest (φ cur).val = true := hguEq.trans hgu1
        simp [hgu1, hgu2, mapVerdict]
      · have hng1 : bitAt g1.is_guest cur.val = false := Bool.eq_false_iff.mpr hgu1
        have hng2 : bitAt g2.is_guest (φ cur).val = false := hguEq.trans hng1
        simp only [hng1, hng2, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        have hsupEq := heq.same_sup cur hwalk hng1
        set p1 := arrGet g1.supervisors cur.val
        set p2 := arrGet g2.supervisors (φ cur).val
        by_cases hp1No : p1 = types.NO_SEAT
        · have hp2No : p2 = types.NO_SEAT := hsupEq.1.mp hp1No
          simp [hp1No, hp2No, mapVerdict]
        · have hp2No : p2 ≠ types.NO_SEAT := fun h => hp1No (hsupEq.1.mpr h)
          have hp2Eq : p2 = φ p1 := hsupEq.2 hp1No
          have hsp1 := hp1.active_sup cur.val hact1.2.2.1 hact1.2.2.2 hng1 hp1No
          have hsp2 := hp2.active_sup (φ cur).val hact2.2.2.1 hact2.2.2.2 hng2 hp2No
          have hp1Lt : p1.val < g1.seat_count.val := hsp1.1
          have hp2Lt : p2.val < g2.seat_count.val := hsp2.1
          have hp1NotGe : ¬ p1.val ≥ g1.seat_count.val := by omega
          have hp2NotGe : ¬ p2.val ≥ g2.seat_count.val := by omega
          have hp1Ne : p1 ≠ cur := fun h => hsp1.2.1 (UScalar.val_eq_of_eq h)
          have hp2Ne : p2 ≠ φ cur := fun h => hsp2.2.1 (UScalar.val_eq_of_eq h)
          have hp1Act : bitAt g1.revoked_mask p1.val = false := hsp1.2.2.1
          have hp2Act : bitAt g2.revoked_mask p2.val = false := hsp2.2.2.1
          simp only [hp1No, hp2No, hp1NotGe, hp2NotGe, hp1Ne, hp2Ne, hp1Act, hp2Act,
            Bool.false_eq_true, ↓reduceIte] at hne ⊢
          rw [hp2Eq]
          have hwalkNext : OnLandlordWalk g1 s1 p1 :=
            onLandlordWalk_trans hwalk
              (OnLandlordWalk.step hng1 hp1No hsp1.1 hp1Ne hp1Act (OnLandlordWalk.refl p1))
          have hact1' : ActiveSeat g1 p1.val := ⟨hact1.1, hact1.2.1, hsp1.1, hp1Act⟩
          have hact2' : ActiveSeat g2 (φ p1).val := by
            rw [← hp2Eq]; exact ⟨hact2.1, hact2.2.1, hsp2.1, hp2Act⟩
          exact ih p1 hwalkNext hact1' hact2' hne
    · have hd2Ne : arrGet dl2 (φ cur).val ≠ types.NO_LANDLORD := fun h => hd1 (hdl.1.mpr h)
      have hd2Eq : arrGet dl2 (φ cur).val = σ (arrGet dl1 cur.val) := (hdl.2 hd1).1
      have hltIff := (hdl.2 hd1).2
      simp only [bne_iff_ne.mpr hd1, bne_iff_ne.mpr hd2Ne, ↓reduceIte]
      by_cases hlt1 : (arrGet dl1 cur.val).val < lc1.val
      · have hlt1' : arrGet dl1 cur.val < lc1 := UScalar.lt_imp _ _ hlt1
        have hlt2 : (arrGet dl2 (φ cur).val).val < lc2.val := by rw [hd2Eq]; exact hltIff.mp hlt1
        have hlt2' : arrGet dl2 (φ cur).val < lc2 := UScalar.lt_imp _ _ hlt2
        have hinh : (φ cur != φ s1) = (cur != s1) := by
          by_cases he : cur = s1
          · simp [he]
          · have hfne : φ cur ≠ φ s1 := fun h => he ((heq.eq_start cur hwalk).mp h)
            simp [bne_iff_ne.mpr he, bne_iff_ne.mpr hfne]
        simp only [hlt1', hlt2', ↓reduceIte]
        simp only [hd2Eq, hinh, mapVerdict]
      · have hlt1' : ¬ (arrGet dl1 cur.val < lc1) := by rw [UScalar.lt_equiv]; exact hlt1
        have hlt2 : ¬ (arrGet dl2 (φ cur).val).val < lc2.val := by
          rw [hd2Eq]; intro h; exact hlt1 (hltIff.mpr h)
        have hlt2' : ¬ (arrGet dl2 (φ cur).val < lc2) := by rw [UScalar.lt_equiv]; exact hlt2
        simp [hlt1', hlt2', mapVerdict]

/-- `CP-SUP-006`: Totality, nearest-explicit-source correctness, guest direct-only isolation,
exact one-step recursion, sufficient-fuel equivalence, and relevant-set result-mapping
equivariance for `landlord.resolve_effective_landlord`. -/
theorem landlord_inheritance_and_noninterference (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (s : Std.U8)
    (hpol : supervision.validate_policy g = ok (.Ok ()))
    (hlc : lc.val ≤ 64)
    (hact : ActiveSeat g s.val) :
    -- 1. Totality and exact agreement with fuel model
    landlord.resolve_effective_landlord g lc dl s =
      liftResult id (resolveWithFuel g lc dl s g.seat_count.val s) ∧
    (∀ fuel, g.seat_count.val ≤ fuel →
      resolveWithFuel g lc dl s fuel s = resolveWithFuel g lc dl s g.seat_count.val s) ∧
    -- 2. Direct explicit assignment stops immediately at `s`
    (arrGet dl s.val ≠ types.NO_LANDLORD →
      if arrGet dl s.val < lc then
        landlord.resolve_effective_landlord g lc dl s =
          ok (.Ok { landlord := arrGet dl s.val, source_seat := s, inherited := false })
      else
        landlord.resolve_effective_landlord g lc dl s = ok (.Err .LandlordUnknown)) ∧
    -- 3. Active guest without direct landlord refuses `LandlordMissing` (never inherits)
    (bitAt g.is_guest s.val = true → arrGet dl s.val = types.NO_LANDLORD →
      landlord.resolve_effective_landlord g lc dl s = ok (.Err .LandlordMissing)) ∧
    -- 4. Root without direct landlord refuses `LandlordMissing`
    (bitAt g.is_guest s.val = false → arrGet dl s.val = types.NO_LANDLORD →
      arrGet g.supervisors s.val = types.NO_SEAT →
      landlord.resolve_effective_landlord g lc dl s = ok (.Err .LandlordMissing)) ∧
    -- 5. Exact one-step upward inheritance recursion for non-guest non-root without direct landlord
    (bitAt g.is_guest s.val = false → arrGet dl s.val = types.NO_LANDLORD →
      arrGet g.supervisors s.val ≠ types.NO_SEAT →
      let sup := arrGet g.supervisors s.val
      (∀ r, landlord.resolve_effective_landlord g lc dl sup = ok (.Ok r) →
        landlord.resolve_effective_landlord g lc dl s =
          ok (.Ok { landlord := r.landlord, source_seat := r.source_seat, inherited := true })) ∧
      (∀ e, landlord.resolve_effective_landlord g lc dl sup = ok (.Err e) →
        landlord.resolve_effective_landlord g lc dl s = ok (.Err e))) ∧
    -- 6. Relevant-set result-mapping equivariance (off-chain & guest noninterference + re-indexing)
    (∀ (g2 : types.PolicyGraph) (lc2 : Std.U8) (dl2 : Array Std.U8 64#usize) (φ σ : Std.U8 → Std.U8),
      LandlordChainEquiv g g2 lc lc2 dl dl2 s φ σ →
      landlord.resolve_effective_landlord g2 lc2 dl2 (φ s) =
        mapResolutionResult φ σ (landlord.resolve_effective_landlord g lc dl s)) := by
  have hp := validate_policy_walk_props g hpol
  have htermAll := (wellFormedAcyclic_iff_terminates g.seat_count.val g.supervisors).mp hp.acyclic
  have hnotCyc : resolveWithFuel g lc dl s g.seat_count.val s ≠ .error .SupervisionCycle :=
    resolveWithFuel_terminates_of_parentPow g hp lc dl s g.seat_count.val s hact
      (htermAll.2 s.val hact.2.2.1)
  have hEqFuel := resolve_effective_landlord_eq_fuel g lc dl s hact hlc
  have hscPos : 0 < g.seat_count.val := by have := hact.1; omega
  have hfuel1 : ∃ f, g.seat_count.val = f + 1 := ⟨g.seat_count.val - 1, by omega⟩
  refine ⟨hEqFuel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel hle
    exact resolveWithFuel_mono g lc dl s g.seat_count.val fuel s hle hnotCyc
  · intro hdNe
    obtain ⟨f, hf⟩ := hfuel1
    rw [hEqFuel, hf]
    unfold resolveWithFuel
    simp only [bne_iff_ne.mpr hdNe, ↓reduceIte]
    by_cases hlt : arrGet dl s.val < lc <;> simp [hlt, liftResult]
  · intro hgu hdNo
    obtain ⟨f, hf⟩ := hfuel1
    rw [hEqFuel, hf]
    unfold resolveWithFuel
    simp [hdNo, hgu, liftResult]
  · intro hng hdNo hsupNo
    obtain ⟨f, hf⟩ := hfuel1
    rw [hEqFuel, hf]
    unfold resolveWithFuel
    simp [hdNo, hng, hsupNo, liftResult]
  · intro hng hdNo hsupNe
    set sup := arrGet g.supervisors s.val
    have hsp := hp.active_sup s.val hact.2.2.1 hact.2.2.2 hng hsupNe
    have hsupLt : sup.val < g.seat_count.val := hsp.1
    have hsupActBit : bitAt g.revoked_mask sup.val = false := hsp.2.2.1
    have hsupAct : ActiveSeat g sup.val := ⟨hact.1, hact.2.1, hsupLt, hsupActBit⟩
    have hsupNotCyc : resolveWithFuel g lc dl sup g.seat_count.val sup ≠ .error .SupervisionCycle :=
      resolveWithFuel_terminates_of_parentPow g hp lc dl sup g.seat_count.val sup hsupAct
        (htermAll.2 sup.val hsupLt)
    have hstepPow : parentPow g.seat_count.val g.supervisors 1 s.val = some sup.val :=
      parentPow_one_some' g.seat_count.val g.supervisors s.val hsupNe hsupLt
    have hsupEqFuel := resolve_effective_landlord_eq_fuel g lc dl sup hsupAct hlc
    -- Relate `resolveWithFuel g lc dl s (sc + 1) s` to `resolveWithFuel g lc dl sup sc sup`
    have hstepUnfold :
        resolveWithFuel g lc dl s (g.seat_count.val + 1) s =
          resolveWithFuel g lc dl s g.seat_count.val sup := by
      conv_lhs => unfold resolveWithFuel
      have hnotGe : ¬ sup.val ≥ g.seat_count.val := by omega
      have hneSelf : sup ≠ s := fun h => hsp.2.1 (UScalar.val_eq_of_eq h)
      have hsupEq : arrGet g.supervisors s.val = sup := rfl
      simp only [hdNo, bne_self_eq_false, hng, hsupEq, hsupNe, hnotGe, hneSelf,
        hsupActBit, Bool.false_eq_true, ↓reduceIte]
    have hmonoS : resolveWithFuel g lc dl s (g.seat_count.val + 1) s =
        resolveWithFuel g lc dl s g.seat_count.val s :=
      resolveWithFuel_mono g lc dl s g.seat_count.val (g.seat_count.val + 1) s (by omega) hnotCyc
    -- Any node reached from `sup` in `<= sc` steps cannot equal `s` (by acyclicity!).
    have hnoReturn : ∀ fuel cur, ActiveSeat g cur.val →
        (∃ k, 1 ≤ k ∧ parentPow g.seat_count.val g.supervisors k s.val = some cur.val) →
        match resolveWithFuel g lc dl sup fuel cur with
        | .ok r => resolveWithFuel g lc dl s fuel cur =
            .ok { landlord := r.landlord, source_seat := r.source_seat, inherited := true }
        | .error e => resolveWithFuel g lc dl s fuel cur = .error e := by
      intro fuel
      induction fuel with
      | zero => intro cur _ _; simp [resolveWithFuel]
      | succ fm ih =>
        intro cur hcurAct ⟨k, hk1, hpk⟩
        have hcurNeS : cur ≠ s := fun heq => by
          rw [heq] at hpk
          exact hp.acyclic.2 s.val hact.2.2.1 k hk1 hpk
        unfold resolveWithFuel
        by_cases hd : arrGet dl cur.val != types.NO_LANDLORD
        · simp only [hd, ↓reduceIte]
          by_cases hlt : arrGet dl cur.val < lc
          · simp [hlt, bne_iff_ne.mpr hcurNeS]
          · simp [hlt]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          by_cases hgu : bitAt g.is_guest cur.val = true
          · simp [hgu]
          · have hcurNg : bitAt g.is_guest cur.val = false := Bool.eq_false_iff.mpr hgu
            simp only [hcurNg, Bool.false_eq_true, ↓reduceIte]
            set p := arrGet g.supervisors cur.val
            by_cases hpNo : p = types.NO_SEAT
            · simp [hpNo]
            · have hsp' := hp.active_sup cur.val hcurAct.2.2.1 hcurAct.2.2.2 hcurNg hpNo
              have hpLt : p.val < g.seat_count.val := hsp'.1
              have hpAct : bitAt g.revoked_mask p.val = false := hsp'.2.2.1
              have hnotGe : ¬ p.val ≥ g.seat_count.val := by omega
              have hne : p ≠ cur := fun h => hsp'.2.1 (UScalar.val_eq_of_eq h)
              simp only [hpNo, hnotGe, hne, hpAct, Bool.false_eq_true, ↓reduceIte]
              have hp1 : parentPow g.seat_count.val g.supervisors 1 cur.val = some p.val :=
                parentPow_one_some' g.seat_count.val g.supervisors cur.val hpNo hpLt
              have hpk1 : parentPow g.seat_count.val g.supervisors (k + 1) s.val = some p.val := by
                rw [parentPow_add g.seat_count.val g.supervisors s.val k 1 cur.val hpk]
                exact hp1
              exact ih p ⟨hcurAct.1, hcurAct.2.1, hpLt, hpAct⟩ ⟨k + 1, by omega, hpk1⟩
    have hrel := hnoReturn g.seat_count.val sup hsupAct ⟨1, Nat.le_refl 1, hstepPow⟩
    constructor
    · intro r hr
      rw [hsupEqFuel] at hr
      have hrv : resolveWithFuel g lc dl sup g.seat_count.val sup = .ok r := by
        cases hres : resolveWithFuel g lc dl sup g.seat_count.val sup with
        | error e => rw [hres] at hr; simp [liftResult] at hr
        | ok r' => rw [hres] at hr; simp [liftResult] at hr; rw [hr]
      rw [hrv] at hrel
      rw [hEqFuel, ← hmonoS, hstepUnfold, hrel]; rfl
    · intro e he
      rw [hsupEqFuel] at he
      have hev : resolveWithFuel g lc dl sup g.seat_count.val sup = .error e := by
        cases hres : resolveWithFuel g lc dl sup g.seat_count.val sup with
        | ok r' => rw [hres] at he; simp [liftResult] at he
        | error e' => rw [hres] at he; simp [liftResult] at he; rw [he]
      rw [hev] at hrel
      rw [hEqFuel, ← hmonoS, hstepUnfold, hrel]; rfl
  · intro g2 lc2 dl2 φ σ heq
    have hp2 := validate_policy_walk_props g2 heq.valid2
    have hterm2 := (wellFormedAcyclic_iff_terminates g2.seat_count.val g2.supervisors).mp hp2.acyclic
    have hnotCyc2 : resolveWithFuel g2 lc2 dl2 (φ s) g2.seat_count.val (φ s) ≠ .error .SupervisionCycle :=
      resolveWithFuel_terminates_of_parentPow g2 hp2 lc2 dl2 (φ s) g2.seat_count.val (φ s) heq.active2
        (hterm2.2 (φ s).val heq.active2.2.2.1)
    let M := max g.seat_count.val g2.seat_count.val
    have hmono1 : resolveWithFuel g lc dl s M s = resolveWithFuel g lc dl s g.seat_count.val s :=
      resolveWithFuel_mono g lc dl s g.seat_count.val M s (Nat.le_max_left _ _) hnotCyc
    have hmono2 : resolveWithFuel g2 lc2 dl2 (φ s) M (φ s) =
        resolveWithFuel g2 lc2 dl2 (φ s) g2.seat_count.val (φ s) :=
      resolveWithFuel_mono g2 lc2 dl2 (φ s) g2.seat_count.val M (φ s) (Nat.le_max_right _ _) hnotCyc2
    have hnotCycM : resolveWithFuel g lc dl s M s ≠ .error .SupervisionCycle := by
      rw [hmono1]; exact hnotCyc
    have heqM := resolveWithFuel_equiv_aux g g2 lc lc2 dl dl2 s φ σ heq hp hp2
      M s (OnLandlordWalk.refl s) hact heq.active2 hnotCycM
    rw [resolve_effective_landlord_eq_fuel g2 lc2 dl2 (φ s) heq.active2 heq.lc2_le,
      hEqFuel, mapResolutionResult_lift, ← hmono2, heqM, hmono1]

/-! ## Part 4: `CP-SUP-005` — Biconditional Total Landlord Accountability (`validate_landlords`) -/

def checkDirectLandlordTableSpec (seat_count lc : Nat) (dl : Array Std.U8 64#usize)
    (errCode : Std.U8) (i : Nat) : Std.U8 :=
  if h : i < 64 then
    let errCode' :=
      if errCode = 0#u8 then
        let d := arrGet dl i
        if i < seat_count then
          if d != types.NO_LANDLORD && decide (d.val ≥ lc) then 1#u8 else errCode
        else if d != types.NO_LANDLORD then 2#u8 else errCode
      else errCode
    checkDirectLandlordTableSpec seat_count lc dl errCode' (i + 1)
  else errCode
termination_by 64 - i

def checkDirectLandlordTableVerdict (seat_count lc : Std.U8) (dl : Array Std.U8 64#usize) :
    Verdict Unit :=
  if seat_count.val = 0 ∨ seat_count.val > 64 then .error .SeatCountOutOfBounds
  else if lc.val > 64 then .error .PolicyCorrupt
  else
    let ec := checkDirectLandlordTableSpec seat_count.val lc.val dl 0#u8 0
    if ec = 1#u8 then .error .LandlordUnknown
    else if ec = 2#u8 then .error .PolicyCorrupt
    else .ok ()

def checkAllActiveLandlordsSpec (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (firstErr : Verdict Unit) (i : Nat) : Verdict Unit :=
  if h : i < g.seat_count.val then
    let nextErr :=
      match firstErr with
      | .ok () =>
        if bitAt g.revoked_mask i then .ok ()
        else
          match resolveEffectiveLandlordSpec g lc dl (pack i) with
          | .ok _ => .ok ()
          | .error e => .error e
      | .error e => .error e
    checkAllActiveLandlordsSpec g lc dl nextErr (i + 1)
  else firstErr
termination_by g.seat_count.val - i

def checkAllActiveLandlordsVerdict (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) : Verdict Unit :=
  if g.seat_count.val = 0 ∨ g.seat_count.val > 64 then .error .SeatCountOutOfBounds
  else checkAllActiveLandlordsSpec g lc dl (.ok ()) 0

def validateLandlordsSpec (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) : Verdict Unit :=
  match validatePolicySpec g with
  | .error e => .error e
  | .ok () =>
    if lc.val > 64 then .error .PolicyCorrupt
    else
      match checkDirectLandlordTableVerdict g.seat_count lc dl with
      | .error e => .error e
      | .ok () => checkAllActiveLandlordsVerdict g lc dl

private def verdictToCore' {α : Type} : Verdict α → core.result.Result α types.CoreError
  | .ok x => .Ok x
  | .error e => .Err e

theorem check_direct_landlord_table_loop_eq (lc : Std.U8) (dl : Array Std.U8 64#usize)
    (count : Std.Usize) (errCode : Std.U8) (i : Std.Usize)
    (_hcount : count.val ≤ 64) (hi : i.val ≤ 64) :
    landlord.check_direct_landlord_table_loop lc dl count errCode i =
      ok (checkDirectLandlordTableSpec count.val lc.val dl errCode i.val) := by
  let inv : (Std.U8 × Std.Usize) → Prop := fun (_, idx) => idx.val ≤ 64
  let measure : (Std.U8 × Std.Usize) → Nat := fun (_, idx) => 64 - idx.val
  let spec : (Std.U8 × Std.Usize) → Std.U8 :=
    fun (ec, idx) => checkDirectLandlordTableSpec count.val lc.val dl ec idx.val
  unfold landlord.check_direct_landlord_table_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨ec, idx⟩ hidx
    unfold landlord.check_direct_landlord_table_loop.body
    by_cases hlt : idx.val < 64
    · left
      have hlt' : idx < types.MAX_SEATS := by rw [UScalar.lt_equiv, max_seats_val]; exact hlt
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      by_cases hec0 : ec = 0#u8
      · subst hec0
        have hget : Array.index_usize dl idx = ok (arrGet dl idx.val) :=
          array_index_usize_ok dl idx (by simp; exact hlt)
        set d := arrGet dl idx.val
        have hdEq : arrGet dl idx.val = d := rfl
        by_cases hic : idx.val < count.val
        · have hic' : idx < count := UScalar.lt_imp _ _ hic
          cases hdNo : (d != types.NO_LANDLORD) with
          | true =>
            by_cases hdGe : d.val ≥ lc.val
            · have hdGe' : d ≥ lc := by rw [ge_iff_le, UScalar.le_equiv]; exact hdGe
              refine ⟨(1#u8, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
              · simp only [hlt', ↓reduceIte, hget, bind_ok, hic', hdNo, hdGe', hi1]
              · dsimp only [inv]; rw [hi1_val]; omega
              · dsimp only [measure]; rw [hi1_val]; omega
              · dsimp only [spec]; rw [hi1_val]
                conv_rhs => unfold checkDirectLandlordTableSpec
                simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hic, hdNo, Bool.true_and, hdGe, decide_true]
            · have hdGe' : ¬ (d ≥ lc) := by rw [ge_iff_le, UScalar.le_equiv]; exact hdGe
              refine ⟨(0#u8, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
              · simp only [hlt', ↓reduceIte, hget, bind_ok, hic', hdNo, hdGe', hi1]
              · dsimp only [inv]; rw [hi1_val]; omega
              · dsimp only [measure]; rw [hi1_val]; omega
              · dsimp only [spec]; rw [hi1_val]
                conv_rhs => unfold checkDirectLandlordTableSpec
                simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hic, hdNo, Bool.true_and, hdGe,
                  decide_false, Bool.false_eq_true]
          | false =>
            refine ⟨(0#u8, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp only [hlt', ↓reduceIte, hget, bind_ok, hic', hdNo, Bool.false_eq_true, hi1]
            · dsimp only [inv]; rw [hi1_val]; omega
            · dsimp only [measure]; rw [hi1_val]; omega
            · dsimp only [spec]; rw [hi1_val]
              conv_rhs => unfold checkDirectLandlordTableSpec
              simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hic, hdNo, Bool.false_and, Bool.false_eq_true]
        · have hic' : ¬ (idx < count) := by rw [UScalar.lt_equiv]; exact hic
          cases hdNo : (d != types.NO_LANDLORD) with
          | true =>
            refine ⟨(2#u8, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp only [hlt', ↓reduceIte, hget, bind_ok, hic', hdNo, hi1]
            · dsimp only [inv]; rw [hi1_val]; omega
            · dsimp only [measure]; rw [hi1_val]; omega
            · dsimp only [spec]; rw [hi1_val]
              conv_rhs => unfold checkDirectLandlordTableSpec
              simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hic, hdNo]
          | false =>
            refine ⟨(0#u8, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp only [hlt', ↓reduceIte, hget, bind_ok, hic', hdNo, Bool.false_eq_true, hi1]
            · dsimp only [inv]; rw [hi1_val]; omega
            · dsimp only [measure]; rw [hi1_val]; omega
            · dsimp only [spec]; rw [hi1_val]
              conv_rhs => unfold checkDirectLandlordTableSpec
              simp only [hlt, ↓reduceDIte, ↓reduceIte, hdEq, hic, hdNo, Bool.false_eq_true]
      · refine ⟨(ec, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hlt', hec0, hi1]
        · dsimp only [inv]; rw [hi1_val]; omega
        · dsimp only [measure]; rw [hi1_val]; omega
        · dsimp only [spec]; rw [hi1_val]
          conv_rhs => unfold checkDirectLandlordTableSpec
          simp [hlt, hec0]
    · right
      have hlt' : ¬ (idx < types.MAX_SEATS) := by rw [UScalar.lt_equiv, max_seats_val]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold checkDirectLandlordTableSpec
      simp [hlt]
  · exact hi

theorem check_direct_landlord_table_eq (seat_count lc : Std.U8) (dl : Array Std.U8 64#usize) :
    landlord.check_direct_landlord_table seat_count lc dl =
      liftResult id (checkDirectLandlordTableVerdict seat_count lc dl) := by
  unfold landlord.check_direct_landlord_table checkDirectLandlordTableVerdict
  by_cases h0 : seat_count.val = 0
  · have hc0 : seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [hc0, liftResult]
  · have hcne : seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hcne, h0, false_or, ↓reduceIte]
    by_cases hgt : seat_count.val > 64
    · have hgt' : seat_count > types.MAX_LANDLORDS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (seat_count > types.MAX_LANDLORDS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp only [hgt', hgt, ↓reduceIte]
      by_cases hlgt : lc.val > 64
      · have hlgt' : lc > types.MAX_LANDLORDS_U8 := by
          rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hlgt
        simp [hlgt', hlgt, liftResult]
      · have hlgt' : ¬ (lc > types.MAX_LANDLORDS_U8) := by
          rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hlgt
        simp only [hlgt', hlgt, ↓reduceIte, lift_eq_ok, bind_ok]
        rw [check_direct_landlord_table_loop_eq lc dl (UScalar.cast .Usize seat_count) 0#u8 0#usize
          (by rw [U8.cast_Usize_val_eq]; omega) (by simp)]
        simp only [U8.cast_Usize_val_eq, zero_usize_val', bind_ok]
        set ec := checkDirectLandlordTableSpec seat_count.val lc.val dl 0#u8 0
        by_cases h1 : ec = 1#u8
        · simp [h1, liftResult]
        · by_cases h2 : ec = 2#u8 <;> simp [h1, h2, liftResult]

theorem check_all_active_landlords_loop_eq (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (count : Std.Usize)
    (firstErr : core.result.Result Unit types.CoreError) (i : Std.Usize)
    (hcount : count.val = g.seat_count.val) (hsc64 : g.seat_count.val ≤ 64)
    (hi : i.val ≤ g.seat_count.val) :
    landlord.check_all_active_landlords_loop g.seat_count g.supervisors g.is_guest
        g.is_gateway g.observe_grants g.message_grants g.gateway_target g.revoked_mask
        lc dl count firstErr i =
      ok (verdictToCore' (checkAllActiveLandlordsSpec g lc dl
        (match firstErr with | .Ok _ => .ok () | .Err e => .error e) i.val)) := by
  let inv : (core.result.Result Unit types.CoreError × Std.Usize) → Prop :=
    fun (_, idx) => idx.val ≤ g.seat_count.val
  let measure : (core.result.Result Unit types.CoreError × Std.Usize) → Nat :=
    fun (_, idx) => g.seat_count.val - idx.val
  let toV : core.result.Result Unit types.CoreError → Verdict Unit
    | .Ok _ => .ok ()
    | .Err e => .error e
  let spec : (core.result.Result Unit types.CoreError × Std.Usize) →
      core.result.Result Unit types.CoreError :=
    fun (fe, idx) => verdictToCore' (checkAllActiveLandlordsSpec g lc dl (toV fe) idx.val)
  unfold landlord.check_all_active_landlords_loop
  apply loop_eq_of_measure _ inv measure spec
  · rintro ⟨fe, idx⟩ hidx
    unfold landlord.check_all_active_landlords_loop.body
    by_cases hlt : idx.val < g.seat_count.val
    · left
      have hlt' : idx < count := by rw [UScalar.lt_equiv, hcount]; exact hlt
      have hi1 : idx + 1#usize = ok (pack (idx.val + 1)) := usize_add_one_eq idx (by omega)
      have hi1_val : (pack (ty := .Usize) (idx.val + 1)).val = idx.val + 1 := pack_usize_val (by omega)
      have hcast8 : UScalar.cast .U8 idx = pack idx.val := cast_usize_u8_eq_pack idx (by omega)
      have hpackVal : (pack (ty := .U8) idx.val).val = idx.val := pack_u8_val (by omega)
      cases fe with
      | Err e =>
        refine ⟨(.Err e, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
        · simp [hlt', hi1]
        · dsimp only [inv]; rw [hi1_val]; omega
        · dsimp only [measure]; rw [hi1_val]; omega
        · dsimp only [spec, toV]; rw [hi1_val]
          conv_rhs => unfold checkAllActiveLandlordsSpec
          simp [hlt]
      | Ok u =>
        cases u
        by_cases hrev : bitAt g.revoked_mask idx.val = true
        · refine ⟨(.Ok (), pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
          · simp [hlt', hcast8, has_bit_eq, hpackVal, hrev, hi1]
          · dsimp only [inv]; rw [hi1_val]; omega
          · dsimp only [measure]; rw [hi1_val]; omega
          · dsimp only [spec, toV]; rw [hi1_val]
            conv_rhs => unfold checkAllActiveLandlordsSpec
            simp [hlt, hrev]
        · have hactBit : bitAt g.revoked_mask idx.val = false := Bool.eq_false_iff.mpr hrev
          have hres := resolve_effective_landlord_eq g lc dl (pack idx.val)
          cases hr : resolveEffectiveLandlordSpec g lc dl (pack idx.val) with
          | ok r =>
            rw [hr] at hres
            have hres' :
                landlord.resolve_effective_landlord
                  { seat_count := g.seat_count, supervisors := g.supervisors,
                    is_guest := g.is_guest, is_gateway := g.is_gateway,
                    observe_grants := g.observe_grants, message_grants := g.message_grants,
                    gateway_target := g.gateway_target, revoked_mask := g.revoked_mask }
                  lc dl (pack idx.val) = ok (core.result.Result.Ok r) := by
              simpa [liftResult] using hres
            refine ⟨(.Ok (), pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp only [hlt', ↓reduceIte, lift_eq_ok, bind_ok, hcast8, has_bit_eq,
                hpackVal, hactBit, Bool.false_eq_true, hres', hi1]
            · dsimp only [inv]; rw [hi1_val]; omega
            · dsimp only [measure]; rw [hi1_val]; omega
            · dsimp only [spec, toV]; rw [hi1_val]
              conv_rhs => unfold checkAllActiveLandlordsSpec
              simp [hlt, hactBit, hr]
          | error e =>
            rw [hr] at hres
            have hres' :
                landlord.resolve_effective_landlord
                  { seat_count := g.seat_count, supervisors := g.supervisors,
                    is_guest := g.is_guest, is_gateway := g.is_gateway,
                    observe_grants := g.observe_grants, message_grants := g.message_grants,
                    gateway_target := g.gateway_target, revoked_mask := g.revoked_mask }
                  lc dl (pack idx.val) = ok (core.result.Result.Err e) := by
              simpa [liftResult] using hres
            refine ⟨(.Err e, pack (idx.val + 1)), ?_, ?_, ?_, ?_⟩
            · simp only [hlt', ↓reduceIte, lift_eq_ok, bind_ok, hcast8, has_bit_eq,
                hpackVal, hactBit, Bool.false_eq_true, hres', hi1]
            · dsimp only [inv]; rw [hi1_val]; omega
            · dsimp only [measure]; rw [hi1_val]; omega
            · dsimp only [spec, toV]; rw [hi1_val]
              conv_rhs => unfold checkAllActiveLandlordsSpec
              simp [hlt, hactBit, hr]
    · right
      have hlt' : ¬ (idx < count) := by rw [UScalar.lt_equiv, hcount]; exact hlt
      simp only [hlt', ↓reduceIte]
      dsimp only [spec]
      conv_rhs => unfold checkAllActiveLandlordsSpec
      simp only [hlt, ↓reduceDIte]
      cases fe <;> rfl
  · exact hi

theorem check_all_active_landlords_eq (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    landlord.check_all_active_landlords g lc dl =
      liftResult id (checkAllActiveLandlordsVerdict g lc dl) := by
  unfold landlord.check_all_active_landlords checkAllActiveLandlordsVerdict
  by_cases h0 : g.seat_count.val = 0
  · have hc0 : g.seat_count = 0#u8 := UScalar.eq_of_val_eq h0
    simp [hc0, liftResult]
  · have hcne : g.seat_count ≠ 0#u8 := fun h => h0 (UScalar.val_eq_of_eq h)
    simp only [hcne, h0, false_or, ↓reduceIte]
    by_cases hgt : g.seat_count.val > 64
    · have hgt' : g.seat_count > types.MAX_LANDLORDS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp [hgt', hgt, liftResult]
    · have hgt' : ¬ (g.seat_count > types.MAX_LANDLORDS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp only [hgt', hgt, ↓reduceIte, lift_eq_ok, bind_ok]
      rw [check_all_active_landlords_loop_eq g lc dl (UScalar.cast .Usize g.seat_count) (.Ok ()) 0#usize
        (U8.cast_Usize_val_eq g.seat_count) (by omega) (by simp)]
      simp only [zero_usize_val']
      cases checkAllActiveLandlordsSpec g lc dl (.ok ()) 0 <;> rfl

theorem validate_landlords_eq (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    landlord.validate_landlords g lc dl = liftResult id (validateLandlordsSpec g lc dl) := by
  unfold landlord.validate_landlords validateLandlordsSpec
  rw [validate_policy_eq]
  cases hp : validatePolicySpec g with
  | error e => simp [liftResult]
  | ok u =>
    cases u
    simp only [liftResult, id_eq, bind_ok, try_branch_ok]
    by_cases hgt : lc.val > 64
    · have hgt' : lc > types.MAX_LANDLORDS_U8 := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp [hgt', hgt]
    · have hgt' : ¬ (lc > types.MAX_LANDLORDS_U8) := by
        rw [gt_iff_lt, UScalar.lt_equiv, max_landlords_u8_val]; exact hgt
      simp only [hgt', hgt, ↓reduceIte, check_direct_landlord_table_eq]
      cases ht : checkDirectLandlordTableVerdict g.seat_count lc dl with
      | error e => simp [liftResult]
      | ok u2 =>
        cases u2
        simp only [liftResult, id_eq, bind_ok, try_branch_ok, check_all_active_landlords_eq]
        cases ha : checkAllActiveLandlordsVerdict g lc dl with
        | error e => simp
        | ok u3 => cases u3; simp

private theorem checkDirectTableSpec_preserved (sc lc : Nat) (dl : Array Std.U8 64#usize) :
    ∀ rem i ec, i + rem = 64 → ec ≠ 0#u8 →
      checkDirectLandlordTableSpec sc lc dl ec i = ec := by
  intro rem
  induction rem with
  | zero =>
    intro i ec hi _; have hge : ¬ i < 64 := by omega
    unfold checkDirectLandlordTableSpec; simp [hge]
  | succ r ih =>
    intro i ec hi hne; have hlt : i < 64 := by omega
    unfold checkDirectLandlordTableSpec; simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
    exact ih (i + 1) ec (by omega) hne

private theorem checkDirectTableSpec_values (sc lc : Nat) (dl : Array Std.U8 64#usize) :
    ∀ rem i ec, i + rem = 64 →
      (ec = 0#u8 ∨ ec = 1#u8 ∨ ec = 2#u8) →
      let r := checkDirectLandlordTableSpec sc lc dl ec i
      r = 0#u8 ∨ r = 1#u8 ∨ r = 2#u8 := by
  intro rem
  induction rem with
  | zero =>
    intro i ec hi hec; have hge : ¬ i < 64 := by omega
    unfold checkDirectLandlordTableSpec; simp only [hge, ↓reduceDIte]; exact hec
  | succ r ih =>
    intro i ec hi hec; have hlt : i < 64 := by omega
    unfold checkDirectLandlordTableSpec; simp only [hlt, ↓reduceDIte]
    apply ih (i + 1) _ (by omega); split_ifs <;> simp [hec]

private theorem checkDirectTableSpec_zero_iff (sc lc : Nat) (dl : Array Std.U8 64#usize) :
    ∀ rem i, i + rem = 64 →
      (checkDirectLandlordTableSpec sc lc dl 0#u8 i = 0#u8 ↔
        (∀ k, i ≤ k → k < sc → k < 64 → arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc) ∧
        (∀ k, i ≤ k → sc ≤ k → k < 64 → arrGet dl k = types.NO_LANDLORD)) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < 64 := by omega
    unfold checkDirectLandlordTableSpec
    simp only [hge, ↓reduceDIte, true_iff]
    exact ⟨fun k _ _ _ => by omega, fun k _ _ _ => by omega⟩
  | succ r ih =>
    intro i hi
    have hlt : i < 64 := by omega
    unfold checkDirectLandlordTableSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases hisc : i < sc
    · simp only [hisc, ↓reduceIte]
      by_cases hbad : (arrGet dl i != types.NO_LANDLORD && decide ((arrGet dl i).val ≥ lc)) = true
      · simp only [hbad, ↓reduceIte]
        rw [checkDirectTableSpec_preserved sc lc dl r (i + 1) 1#u8 (by omega) (by decide)]
        constructor
        · intro h; cases h
        · rintro ⟨h1, _⟩
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hbad
          rcases h1 i (Nat.le_refl i) hisc hlt with hno | hlt'
          · exact absurd hno hbad.1
          · omega
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        rw [ih (i + 1) (by omega)]
        have hiOk : arrGet dl i = types.NO_LANDLORD ∨ (arrGet dl i).val < lc := by
          by_cases hno : arrGet dl i = types.NO_LANDLORD
          · exact Or.inl hno
          · right
            by_contra hge
            have hge' : (arrGet dl i).val ≥ lc := by omega
            exact hbad (by simp [bne_iff_ne.mpr hno, hge'])
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun k hik hksc hk64 => ?_, fun k hik hksc hk64 => h2 k (by omega) hksc hk64⟩
          by_cases hkeq : k = i
          · subst hkeq; exact hiOk
          · exact h1 k (by omega) hksc hk64
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hik hksc hk64 => h1 k (by omega) hksc hk64,
            fun k hik hksc hk64 => h2 k (by omega) hksc hk64⟩
    · simp only [hisc, ↓reduceIte]
      by_cases hdNo : (arrGet dl i != types.NO_LANDLORD) = true
      · simp only [hdNo, ↓reduceIte]
        rw [checkDirectTableSpec_preserved sc lc dl r (i + 1) 2#u8 (by omega) (by decide)]
        constructor
        · intro h; cases h
        · rintro ⟨_, h2⟩
          have hne : arrGet dl i ≠ types.NO_LANDLORD := bne_iff_ne.mp hdNo
          exact absurd (h2 i (Nat.le_refl i) (by omega) hlt) hne
      · simp only [hdNo, Bool.false_eq_true, ↓reduceIte]
        have hiNo : arrGet dl i = types.NO_LANDLORD := by
          by_contra hne; exact hdNo (bne_iff_ne.mpr hne)
        rw [ih (i + 1) (by omega)]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun k hik hksc hk64 => h1 k (by omega) hksc hk64, fun k hik hksc hk64 => ?_⟩
          by_cases hkeq : k = i
          · subst hkeq; exact hiNo
          · exact h2 k (by omega) hksc hk64
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hik hksc hk64 => h1 k (by omega) hksc hk64,
            fun k hik hksc hk64 => h2 k (by omega) hksc hk64⟩

private theorem checkDirectTableSpec_first_unknown (sc lc : Nat) (dl : Array Std.U8 64#usize) :
    ∀ rem i (target : Nat), i + rem = 64 → i ≤ target → target < sc → sc ≤ 64 →
      (∀ k, i ≤ k → k < target → arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc) →
      arrGet dl target ≠ types.NO_LANDLORD → (arrGet dl target).val ≥ lc →
      checkDirectLandlordTableSpec sc lc dl 0#u8 i = 1#u8 := by
  intro rem
  induction rem with
  | zero => intro i target hi _ _ _ _ _ _; omega
  | succ r ih =>
    intro i target hi hit htsc hsc64 hprev hne hge
    have hlt : i < 64 := by omega
    have hisc : i < sc := by omega
    unfold checkDirectLandlordTableSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte, hisc]
    by_cases hEq : i = target
    · subst hEq
      have hbad : (arrGet dl i != types.NO_LANDLORD && decide ((arrGet dl i).val ≥ lc)) = true := by
        simp [bne_iff_ne.mpr hne, hge]
      simp only [hbad, ↓reduceIte]
      exact checkDirectTableSpec_preserved sc lc dl r (i + 1) 1#u8 (by omega) (by decide)
    · have hiOk := hprev i (Nat.le_refl i) (by omega)
      have hgood : (arrGet dl i != types.NO_LANDLORD && decide ((arrGet dl i).val ≥ lc)) = false := by
        rcases hiOk with hno | hlt'
        · simp [hno]
        · have hng : ¬ ((arrGet dl i).val ≥ lc) := by omega
          simp [hng]
      simp only [hgood, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) target (by omega) (by omega) htsc hsc64
        (fun k hik hkt => hprev k (by omega) hkt) hne hge

private theorem checkDirectTableSpec_first_trailing (sc lc : Nat) (dl : Array Std.U8 64#usize) :
    ∀ rem i (target : Nat), i + rem = 64 → i ≤ target → sc ≤ target → target < 64 →
      (∀ k, i ≤ k → k < sc → k < 64 → arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc) →
      (∀ k, i ≤ k → sc ≤ k → k < target → arrGet dl k = types.NO_LANDLORD) →
      arrGet dl target ≠ types.NO_LANDLORD →
      checkDirectLandlordTableSpec sc lc dl 0#u8 i = 2#u8 := by
  intro rem
  induction rem with
  | zero => intro i target hi _ _ _ _ _ _; omega
  | succ r ih =>
    intro i target hi hit hscT ht64 hlow hhi hne
    have hlt : i < 64 := by omega
    unfold checkDirectLandlordTableSpec
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases hisc : i < sc
    · simp only [hisc, ↓reduceIte]
      have hiOk := hlow i (Nat.le_refl i) hisc hlt
      have hgood : (arrGet dl i != types.NO_LANDLORD && decide ((arrGet dl i).val ≥ lc)) = false := by
        rcases hiOk with hno | hlt'
        · simp [hno]
        · have hng : ¬ ((arrGet dl i).val ≥ lc) := by omega
          simp [hng]
      simp only [hgood, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) target (by omega) (by omega) hscT ht64
        (fun k hik => hlow k (by omega)) (fun k hik => hhi k (by omega)) hne
    · simp only [hisc, ↓reduceIte]
      by_cases hEq : i = target
      · subst hEq
        have hdNo : (arrGet dl i != types.NO_LANDLORD) = true := bne_iff_ne.mpr hne
        simp only [hdNo, ↓reduceIte]
        exact checkDirectTableSpec_preserved sc lc dl r (i + 1) 2#u8 (by omega) (by decide)
      · have hiNo : arrGet dl i = types.NO_LANDLORD := hhi i (Nat.le_refl i) (by omega) (by omega)
        simp only [hiNo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) target (by omega) (by omega) hscT ht64
          (fun k hik => hlow k (by omega)) (fun k hik => hhi k (by omega)) hne

private theorem checkAllActiveSpec_err_preserved (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    ∀ rem i e, i + rem = g.seat_count.val →
      checkAllActiveLandlordsSpec g lc dl (.error e) i = .error e := by
  intro rem
  induction rem with
  | zero =>
    intro i e hi; have hge : ¬ i < g.seat_count.val := by omega
    unfold checkAllActiveLandlordsSpec; simp [hge]
  | succ r ih =>
    intro i e hi; have hlt : i < g.seat_count.val := by omega
    unfold checkAllActiveLandlordsSpec; simp only [hlt, ↓reduceDIte]
    exact ih (i + 1) e (by omega)

private theorem checkAllActiveSpec_ok_iff (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    ∀ rem i, i + rem = g.seat_count.val →
      (checkAllActiveLandlordsSpec g lc dl (.ok ()) i = .ok () ↔
        ∀ k, i ≤ k → k < g.seat_count.val → bitAt g.revoked_mask k = false →
          ∃ r, resolveEffectiveLandlordSpec g lc dl (pack k) = .ok r) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ i < g.seat_count.val := by omega
    unfold checkAllActiveLandlordsSpec
    simp only [hge, ↓reduceDIte, true_iff]
    intro k _ _ _; omega
  | succ r ih =>
    intro i hi
    have hlt : i < g.seat_count.val := by omega
    unfold checkAllActiveLandlordsSpec
    simp only [hlt, ↓reduceDIte]
    by_cases hrev : bitAt g.revoked_mask i = true
    · simp only [hrev, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro hrest k hik hkn hact
        by_cases hkeq : k = i
        · subst hkeq; rw [hrev] at hact; cases hact
        · exact hrest k (by omega) hkn hact
      · intro hall k hik hkn hact
        exact hall k (by omega) hkn hact
    · have hactI : bitAt g.revoked_mask i = false := Bool.eq_false_iff.mpr hrev
      simp only [hactI, Bool.false_eq_true, ↓reduceIte]
      cases hr : resolveEffectiveLandlordSpec g lc dl (pack i) with
      | error e =>
        dsimp only
        rw [checkAllActiveSpec_err_preserved g lc dl r (i + 1) e (by omega)]
        constructor
        · intro h; cases h
        · intro hall
          obtain ⟨res, hres⟩ := hall i (Nat.le_refl i) hlt hactI
          rw [hr] at hres; cases hres
      | ok res =>
        dsimp only
        rw [ih (i + 1) (by omega)]
        constructor
        · intro hrest k hik hkn hact
          by_cases hkeq : k = i
          · subst hkeq; exact ⟨res, hr⟩
          · exact hrest k (by omega) hkn hact
        · intro hall k hik hkn hact
          exact hall k (by omega) hkn hact

private theorem checkAllActiveSpec_first_err (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    ∀ rem i (target : Nat) (e : types.CoreError), i + rem = g.seat_count.val →
      i ≤ target → target < g.seat_count.val →
      (∀ k, i ≤ k → k < target → bitAt g.revoked_mask k = false →
        ∃ r, resolveEffectiveLandlordSpec g lc dl (pack k) = .ok r) →
      bitAt g.revoked_mask target = false →
      resolveEffectiveLandlordSpec g lc dl (pack target) = .error e →
      checkAllActiveLandlordsSpec g lc dl (.ok ()) i = .error e := by
  intro rem
  induction rem with
  | zero => intro i target _ hi _ _ _ _ _; omega
  | succ r ih =>
    intro i target e hi hit htsc hprev hactT herr
    have hlt : i < g.seat_count.val := by omega
    unfold checkAllActiveLandlordsSpec
    simp only [hlt, ↓reduceDIte]
    by_cases hEq : i = target
    · subst hEq
      simp only [hactT, Bool.false_eq_true, ↓reduceIte, herr]
      exact checkAllActiveSpec_err_preserved g lc dl r (i + 1) e (by omega)
    · by_cases hrev : bitAt g.revoked_mask i = true
      · simp only [hrev, ↓reduceIte]
        exact ih (i + 1) target e (by omega) (by omega) htsc
          (fun k hik => hprev k (by omega)) hactT herr
      · have hactI : bitAt g.revoked_mask i = false := Bool.eq_false_iff.mpr hrev
        obtain ⟨res, hres⟩ := hprev i (Nat.le_refl i) (by omega) hactI
        simp only [hactI, Bool.false_eq_true, ↓reduceIte, hres]
        exact ih (i + 1) target e (by omega) (by omega) htsc
          (fun k hik => hprev k (by omega)) hactT herr

private theorem resolveWithFuel_ok_props (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) (orig : Std.U8) :
    ∀ fuel cur r, resolveWithFuel g lc dl orig fuel cur = .ok r →
      r.landlord.val < lc.val ∧
      (cur = orig → bitAt g.is_guest orig.val = true → r.inherited = false ∧ r.source_seat = orig) := by
  intro fuel
  induction fuel with
  | zero => intro cur r h; simp [resolveWithFuel] at h
  | succ f ih =>
    intro cur r h
    unfold resolveWithFuel at h
    by_cases hd : arrGet dl cur.val != types.NO_LANDLORD
    · simp only [hd, ↓reduceIte] at h
      by_cases hlt : arrGet dl cur.val < lc
      · simp only [hlt, ↓reduceIte, Except.ok.injEq] at h
        subst h
        refine ⟨(UScalar.lt_equiv _ _).mp hlt, ?_⟩
        intro hco _
        subst hco
        exact ⟨by simp, rfl⟩
      · simp [hlt] at h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hgu : bitAt g.is_guest cur.val = true
      · simp [hgu] at h
      · have hng : bitAt g.is_guest cur.val = false := Bool.eq_false_iff.mpr hgu
        simp only [hng, Bool.false_eq_true, ↓reduceIte] at h
        set s := arrGet g.supervisors cur.val
        by_cases h1 : s = types.NO_SEAT
        · simp [h1] at h
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : s.val ≥ g.seat_count.val
          · simp [h2] at h
          · simp only [h2, ↓reduceIte] at h
            by_cases h3 : s = cur
            · simp [h3] at h
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : bitAt g.revoked_mask s.val = true
              · simp [h4] at h
              · have h4f : bitAt g.revoked_mask s.val = false := Bool.eq_false_iff.mpr h4
                simp only [h4f, Bool.false_eq_true, ↓reduceIte] at h
                have hrec := ih s r h
                refine ⟨hrec.1, ?_⟩
                intro hco hguOrig
                subst hco
                rw [hguOrig] at hng; cases hng

/-- Independent mathematical characterization of total landlord accountability (`CP-SUP-005`). -/
def LandlordsValid (g : types.PolicyGraph) (lc : Std.U8) (dl : Array Std.U8 64#usize) : Prop :=
  supervision.validate_policy g = ok (.Ok ()) ∧
  lc.val ≤ 64 ∧
  (∀ i, i < g.seat_count.val →
    arrGet dl i = types.NO_LANDLORD ∨ (arrGet dl i).val < lc.val) ∧
  (∀ i, g.seat_count.val ≤ i → i < 64 → arrGet dl i = types.NO_LANDLORD) ∧
  (∀ s : Std.U8, ActiveSeat g s.val →
    ∃ r, landlord.resolve_effective_landlord g lc dl s = ok (.Ok r) ∧
      r.landlord.val < lc.val ∧
      (bitAt g.is_guest s.val = true → r.inherited = false ∧ r.source_seat = s))

/-! ### Concrete Positive Acceptance Witnesses (`CP-SUP-005`) -/

def witnessSingleRootGraph : types.PolicyGraph :=
  { seat_count := 1#u8
  , supervisors := supSingleRoot
  , is_guest := 0#u64
  , is_gateway := 0#u64
  , observe_grants := Array.repeat 64#usize 0#u64
  , message_grants := Array.repeat 64#usize 0#u64
  , gateway_target := supSingleRoot
  , revoked_mask := 0#u64 }

def witnessSingleRootDL : Array Std.U8 64#usize :=
  (Array.repeat 64#usize types.NO_LANDLORD).set 0#usize 0#u8

def witnessInheritGraph : types.PolicyGraph :=
  { seat_count := 2#u8
  , supervisors := (Array.repeat 64#usize types.NO_SEAT).set 1#usize 0#u8
  , is_guest := 0#u64
  , is_gateway := 0#u64
  , observe_grants := (Array.repeat 64#usize 0#u64).set 1#usize 1#u64
  , message_grants := (Array.repeat 64#usize 0#u64).set 1#usize 1#u64
  , gateway_target := supSingleRoot
  , revoked_mask := 0#u64 }

def witnessGuestGraph : types.PolicyGraph :=
  { seat_count := 3#u8
  , supervisors := ((Array.repeat 64#usize types.NO_SEAT).set 1#usize 0#u8).set 2#usize 0#u8
  , is_guest := 4#u64
  , is_gateway := 2#u64
  , observe_grants := ((Array.repeat 64#usize 0#u64).set 1#usize 1#u64).set 2#usize 2#u64
  , message_grants := ((Array.repeat 64#usize 0#u64).set 1#usize 1#u64).set 2#usize 2#u64
  , gateway_target := (Array.repeat 64#usize types.NO_SEAT).set 2#usize 1#u8
  , revoked_mask := 0#u64 }

def witnessGuestDL : Array Std.U8 64#usize :=
  ((Array.repeat 64#usize types.NO_LANDLORD).set 0#usize 0#u8).set 2#usize 1#u8

private theorem landlord_total_accountability_iff (g : types.PolicyGraph) (lc : Std.U8)
    (dl : Array Std.U8 64#usize) :
    landlord.validate_landlords g lc dl = ok (.Ok ()) ↔ LandlordsValid g lc dl := by
  rw [validate_landlords_eq]
  unfold validateLandlordsSpec LandlordsValid
  constructor
  · intro h
    cases hp : validatePolicySpec g with
    | error e => rw [hp] at h; simp [liftResult] at h
    | ok u =>
      cases u
      rw [hp] at h; dsimp only at h
      have hpol : supervision.validate_policy g = ok (.Ok ()) := by
        rw [validate_policy_eq, hp]; rfl
      have hwp := validate_policy_walk_props g hpol
      have hsc1 : 1 ≤ g.seat_count.val := hwp.acyclic.1.1
      have hsc64 : g.seat_count.val ≤ 64 := hwp.acyclic.1.2.1
      by_cases hlgt : lc.val > 64
      · simp [hlgt, liftResult] at h
      simp only [hlgt, ↓reduceIte] at h
      have hlc64 : lc.val ≤ 64 := by omega
      cases ht : checkDirectLandlordTableVerdict g.seat_count lc dl with
      | error e => rw [ht] at h; simp [liftResult] at h
      | ok u2 =>
        cases u2
        rw [ht] at h; dsimp only at h
        have hscOk : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
        have hec0 : checkDirectLandlordTableSpec g.seat_count.val lc.val dl 0#u8 0 = 0#u8 := by
          unfold checkDirectLandlordTableVerdict at ht
          simp only [hscOk, hlgt, ↓reduceIte] at ht
          rcases checkDirectTableSpec_values g.seat_count.val lc.val dl 64 0 0#u8
              (by omega) (Or.inl rfl) with h0 | h1 | h2
          · exact h0
          · simp [h1] at ht
          · simp [h2] at ht
        have htab := (checkDirectTableSpec_zero_iff g.seat_count.val lc.val dl 64 0 (by omega)).mp hec0
        have haOk : checkAllActiveLandlordsVerdict g lc dl = .ok () := by
          cases ha : checkAllActiveLandlordsVerdict g lc dl with
          | error e => rw [ha] at h; simp [liftResult] at h
          | ok u3 => cases u3; rfl
        unfold checkAllActiveLandlordsVerdict at haOk
        simp only [hscOk, ↓reduceIte] at haOk
        have hallAct := (checkAllActiveSpec_ok_iff g lc dl g.seat_count.val 0 (by omega)).mp haOk
        refine ⟨hpol, hlc64, fun i hi => htab.1 i (Nat.zero_le i) hi (by omega),
          fun i hi1 hi2 => htab.2 i (Nat.zero_le i) hi1 hi2, ?_⟩
        intro s hact
        obtain ⟨r, hr⟩ := hallAct s.val (Nat.zero_le s.val) hact.2.2.1 hact.2.2.2
        rw [pack_self] at hr
        have hres : landlord.resolve_effective_landlord g lc dl s = ok (.Ok r) := by
          rw [resolve_effective_landlord_eq, hr]; rfl
        have hfuelEq := resolve_effective_landlord_eq_fuel g lc dl s hact hlc64
        rw [hfuelEq] at hres
        have hrf : resolveWithFuel g lc dl s g.seat_count.val s = .ok r := by
          cases hx : resolveWithFuel g lc dl s g.seat_count.val s with
          | error e => rw [hx] at hres; simp [liftResult] at hres
          | ok r' => rw [hx] at hres; simp [liftResult] at hres; rw [hres]
        have hprops := resolveWithFuel_ok_props g lc dl s g.seat_count.val s r hrf
        exact ⟨r, by rw [resolve_effective_landlord_eq, hr]; rfl, hprops.1, hprops.2 rfl⟩
  · rintro ⟨hpol, hlc64, hlow, hhigh, hall⟩
    have hvp : validatePolicySpec g = .ok () := by
      rw [validate_policy_eq] at hpol
      cases hx : validatePolicySpec g with
      | error e => rw [hx] at hpol; simp [liftResult] at hpol
      | ok u => cases u; rfl
    have hwp := validate_policy_walk_props g hpol
    have hsc1 : 1 ≤ g.seat_count.val := hwp.acyclic.1.1
    have hsc64 : g.seat_count.val ≤ 64 := hwp.acyclic.1.2.1
    have hscOk : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hlNotGt : ¬ lc.val > 64 := by omega
    have hec0 : checkDirectLandlordTableSpec g.seat_count.val lc.val dl 0#u8 0 = 0#u8 :=
      (checkDirectTableSpec_zero_iff g.seat_count.val lc.val dl 64 0 (by omega)).mpr
        ⟨fun k _ hk _ => hlow k hk, fun k _ hk1 hk2 => hhigh k hk1 hk2⟩
    have htOk : checkDirectLandlordTableVerdict g.seat_count lc dl = .ok () := by
      unfold checkDirectLandlordTableVerdict
      simp [hscOk, hlNotGt, hec0]
    have haOk : checkAllActiveLandlordsVerdict g lc dl = .ok () := by
      unfold checkAllActiveLandlordsVerdict
      simp only [hscOk, ↓reduceIte]
      apply (checkAllActiveSpec_ok_iff g lc dl g.seat_count.val 0 (by omega)).mpr
      intro k _ hkn hrev
      have hpk : (pack (ty := .U8) k).val = k := pack_u8_val (by omega)
      obtain ⟨r, hr, _, _⟩ := hall (pack k) ⟨hsc1, hsc64, by rw [hpk]; exact hkn, by rw [hpk]; exact hrev⟩
      rw [resolve_effective_landlord_eq] at hr
      cases hx : resolveEffectiveLandlordSpec g lc dl (pack k) with
      | error e => rw [hx] at hr; simp [liftResult] at hr
      | ok r' => exact ⟨r', rfl⟩
    rw [hvp]
    simp [hlNotGt, htOk, haOk, liftResult]

private theorem u8_val_0 : (0#u8).val = 0 := rfl
private theorem u8_val_1 : (1#u8).val = 1 := rfl
private theorem u8_val_2 : (2#u8).val = 2 := rfl
private theorem u8_val_3 : (3#u8).val = 3 := rfl

private theorem pack_u8_0 : (pack (ty := .U8) 0) = 0#u8 :=
  UScalar.eq_of_val_eq (by rw [pack_u8_val (by omega)]; rfl)

private theorem pack_u8_1 : (pack (ty := .U8) 1) = 1#u8 :=
  UScalar.eq_of_val_eq (by rw [pack_u8_val (by omega)]; rfl)

private theorem pack_u8_2 : (pack (ty := .U8) 2) = 2#u8 :=
  UScalar.eq_of_val_eq (by rw [pack_u8_val (by omega)]; rfl)

private theorem zero_ne_no_seat : (0#u8 : Std.U8) ≠ types.NO_SEAT := by
  intro h; have := UScalar.val_eq_of_eq h; rw [no_seat_val] at this; simp at this

private theorem zero_bne_no_seat : (0#u8 != types.NO_SEAT) = true :=
  bne_iff_ne.mpr zero_ne_no_seat

private theorem zero_bne_no_landlord : (0#u8 != types.NO_LANDLORD) = true :=
  bne_iff_ne.mpr (fun h => by have := UScalar.val_eq_of_eq h; rw [no_landlord_val] at this; simp at this)

private theorem one_bne_no_landlord : (1#u8 != types.NO_LANDLORD) = true :=
  bne_iff_ne.mpr (fun h => by have := UScalar.val_eq_of_eq h; rw [no_landlord_val] at this; simp at this)

private theorem walkToRootSpec_done (n : Nat) (sup : Array Std.U8 64#usize)
    (cur status depth : Std.U8) (hst : status ≠ 0#u8) :
    ∀ rem steps, steps + rem = n →
      walkToRootSpec n sup cur status depth steps = (status, depth) := by
  intro rem
  induction rem with
  | zero =>
    intro steps h
    unfold walkToRootSpec
    have hge : ¬ steps < n := by omega
    simp [hge]
  | succ r ih =>
    intro steps h
    unfold walkToRootSpec
    have hlt : steps < n := by omega
    simp only [hlt, ↓reduceDIte, hst, ↓reduceIte]
    exact ih (steps + 1) (by omega)

private theorem walkToRootVerdict_root (sc : Std.U8) (sup : Array Std.U8 64#usize) (start : Std.U8)
    (hsc1 : 1 ≤ sc.val) (hsc64 : sc.val ≤ 64) (hs : start.val < sc.val)
    (hroot : arrGet sup start.val = types.NO_SEAT) :
    walkToRootVerdict sc sup start = .ok 1#u8 := by
  unfold walkToRootVerdict
  have hscOk : ¬ (sc.val = 0 ∨ sc.val > 64) := by omega
  have hsOk : ¬ start.val ≥ sc.val := by omega
  simp only [hscOk, hsOk, ↓reduceIte]
  have hw : walkToRootSpec sc.val sup start 0#u8 0#u8 0 = (1#u8, 1#u8) := by
    unfold walkToRootSpec
    have h0 : (0 : Nat) < sc.val := by omega
    simp only [h0, ↓reduceDIte, ↓reduceIte, hroot]
    exact walkToRootSpec_done sc.val sup start 1#u8 1#u8 (by decide) (sc.val - 1) 1 (by omega)
  rw [hw]; simp

private theorem walkToRootVerdict_one_hop (sc : Std.U8) (sup : Array Std.U8 64#usize)
    (start par : Std.U8) (hsc2 : 2 ≤ sc.val) (hsc64 : sc.val ≤ 64)
    (hs : start.val < sc.val) (hp : par.val < sc.val)
    (hpar : arrGet sup start.val = par) (hpne : par ≠ types.NO_SEAT)
    (hneself : par ≠ start) (hproot : arrGet sup par.val = types.NO_SEAT) :
    walkToRootVerdict sc sup start = .ok 2#u8 := by
  unfold walkToRootVerdict
  have hscOk : ¬ (sc.val = 0 ∨ sc.val > 64) := by omega
  have hsOk : ¬ start.val ≥ sc.val := by omega
  simp only [hscOk, hsOk, ↓reduceIte]
  have hw : walkToRootSpec sc.val sup start 0#u8 0#u8 0 = (1#u8, 2#u8) := by
    unfold walkToRootSpec
    have h0 : (0 : Nat) < sc.val := by omega
    have hpnge : ¬ par.val ≥ sc.val := by omega
    simp only [h0, ↓reduceDIte, ↓reduceIte, hpar, hpne, hpnge, hneself]
    unfold walkToRootSpec
    have h1 : (1 : Nat) < sc.val := by omega
    simp only [h1, ↓reduceDIte, ↓reduceIte, hproot]
    exact walkToRootSpec_done sc.val sup par 1#u8 2#u8 (by decide) (sc.val - 2) 2 (by omega)
  rw [hw]; simp

private theorem checkSupAcyclicSpec_step (sc : Std.U8) (sup : Array Std.U8 64#usize)
    (i : Nat) (hi : i < sc.val) (d : Std.U8)
    (hw : walkToRootVerdict sc sup (pack i) = .ok d) :
    checkSupAcyclicSpec sc sup (.ok ()) i = checkSupAcyclicSpec sc sup (.ok ()) (i + 1) := by
  conv_lhs => unfold checkSupAcyclicSpec
  simp only [hi, ↓reduceDIte, hw]

private theorem witness_single_root_pol :
    supervision.validate_policy witnessSingleRootGraph = ok (.Ok ()) := by
  rw [validate_policy_eq]
  have hv : validatePolicySpec witnessSingleRootGraph = .ok () := by
    have hsup0 : arrGet witnessSingleRootGraph.supervisors 0 = types.NO_SEAT :=
      arrGet_repeat types.NO_SEAT 0 (by simp)
    have hobs0 : arrGet witnessSingleRootGraph.observe_grants 0 = 0#u64 :=
      arrGet_repeat 0#u64 0 (by simp)
    have hmsg0 : arrGet witnessSingleRootGraph.message_grants 0 = 0#u64 :=
      arrGet_repeat 0#u64 0 (by simp)
    have hgw0 : arrGet witnessSingleRootGraph.gateway_target 0 = types.NO_SEAT :=
      arrGet_repeat types.NO_SEAT 0 (by simp)
    have hmask0 : (0#u64 &&& ~~~validSeatMask 1) = 0#u64 := by decide
    have hgb : grantBoundsOk witnessSingleRootGraph.observe_grants
        witnessSingleRootGraph.message_grants (~~~validSeatMask 1) 1 0 = true := by
      unfold grantBoundsOk; simp only [Nat.zero_lt_one, ↓reduceDIte, hobs0, hmsg0, hmask0,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold grantBoundsOk; simp
    have hcb : checkSupBoundsVerdict 1#u8 witnessSingleRootGraph.supervisors = .ok () := by
      unfold checkSupBoundsVerdict checkSupBoundsSpec
      simp only [u8_val_1, show ¬ ((1 : Nat) = 0 ∨ 1 > 64) by decide, ↓reduceIte,
        Nat.zero_lt_one, ↓reduceDIte, hsup0, no_seat_val,
        ne_eq, not_true_eq_false, false_and, show ¬ (255 : Nat) = 0 by decide]
      unfold checkSupBoundsSpec; simp
    have hw0 : walkToRootVerdict 1#u8 witnessSingleRootGraph.supervisors 0#u8 = .ok 1#u8 :=
      walkToRootVerdict_root 1#u8 witnessSingleRootGraph.supervisors 0#u8
        (by decide) (by decide) (by decide) hsup0
    have hca : checkSupAcyclicVerdict 1#u8 witnessSingleRootGraph.supervisors = .ok () := by
      unfold checkSupAcyclicVerdict
      simp only [u8_val_1, show ¬ ((1 : Nat) = 0 ∨ 1 > 64) by decide, ↓reduceIte]
      rw [checkSupAcyclicSpec_step 1#u8 witnessSingleRootGraph.supervisors 0 (by decide) 1#u8
        (by rw [pack_u8_0]; exact hw0)]
      unfold checkSupAcyclicSpec; simp
    have hsup : validateSupervisionSpec 1#u8 witnessSingleRootGraph.supervisors = .ok () := by
      unfold validateSupervisionSpec
      simp only [u8_val_1, show ¬ ((1 : Nat) = 0 ∨ 1 > 64) by decide, ↓reduceIte, hcb, hca]
    have hmo : msgImpliesObsOk witnessSingleRootGraph.observe_grants
        witnessSingleRootGraph.message_grants 1 0 = true := by
      unfold msgImpliesObsOk; simp only [Nat.zero_lt_one, ↓reduceDIte, hobs0, hmsg0]
      have hz : (0#u64 &&& ~~~0#u64) = 0#u64 := by decide
      simp only [hz, beq_self_eq_true, Bool.true_and]
      unfold msgImpliesObsOk; simp
    have hgr : guestRulesOk 1#u8 witnessSingleRootGraph.supervisors 0#u64 0#u64
        witnessSingleRootGraph.observe_grants witnessSingleRootGraph.message_grants
        witnessSingleRootGraph.gateway_target 0#u64 1 0 = true := by
      unfold guestRulesOk guestRuleAtBool
      simp only [Nat.zero_lt_one, ↓reduceDIte, hsup0, hgw0, bitAt_zero, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold guestRulesOk; simp
    have hsa : supAuthOk witnessSingleRootGraph.supervisors 0#u64
        witnessSingleRootGraph.observe_grants witnessSingleRootGraph.message_grants 0#u64 1 0 = true := by
      unfold supAuthOk supAuthAtBool
      simp only [Nat.zero_lt_one, ↓reduceDIte, hsup0, bitAt_zero, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.true_and]
      unfold supAuthOk; simp
    have hgg : (0#u64 &&& 0#u64) = 0#u64 := by decide
    have hsc1 : witnessSingleRootGraph.seat_count = 1#u8 := rfl
    have hig1 : witnessSingleRootGraph.is_guest = 0#u64 := rfl
    have hgw1 : witnessSingleRootGraph.is_gateway = 0#u64 := rfl
    have hrv1 : witnessSingleRootGraph.revoked_mask = 0#u64 := rfl
    unfold validatePolicySpec
    simp only [hsc1, hig1, hgw1, hrv1, u8_val_1, show ¬ ((1 : Nat) = 0 ∨ 1 > 64) by decide,
      ↓reduceIte, hmask0, ne_eq, not_true_eq_false, or_self, hgb, hsup, hmo, hgg, hgr, hsa,
      Bool.not_true, Bool.false_eq_true]
  rw [hv]; rfl

private theorem witness_single_root_ok :
    landlord.validate_landlords witnessSingleRootGraph 1#u8 witnessSingleRootDL = ok (.Ok ()) := by
  apply (landlord_total_accountability_iff witnessSingleRootGraph 1#u8 witnessSingleRootDL).mpr
  have hdl0 : arrGet witnessSingleRootDL 0 = 0#u8 := by
    rw [witnessSingleRootDL]
    simpa using arrGet_set_eq (Array.repeat 64#usize types.NO_LANDLORD) 0#usize 0#u8 (by simp)
  have hdlPos : ∀ i, 1 ≤ i → i < 64 → arrGet witnessSingleRootDL i = types.NO_LANDLORD := by
    intro i hi1 hi64
    rw [witnessSingleRootDL, arrGet_set_ne _ _ i _ (by simp; omega)]
    exact arrGet_repeat types.NO_LANDLORD i (by simp; exact hi64)
  refine ⟨witness_single_root_pol, by decide, ?_, fun i hi1 hi64 => hdlPos i hi1 hi64, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0; right; rw [hdl0]; decide
  · intro s hact
    have hlt : s.val < 1 := by simpa [witnessSingleRootGraph] using hact.2.2.1
    have hs0 : s = 0#u8 := UScalar.eq_of_val_eq (by change s.val = 0; omega)
    subst hs0
    refine ⟨{ landlord := 0#u8, source_seat := 0#u8, inherited := false }, ?_, by decide,
      fun h => by simp [witnessSingleRootGraph] at h⟩
    rw [resolve_effective_landlord_eq_fuel witnessSingleRootGraph 1#u8 witnessSingleRootDL 0#u8 hact (by decide)]
    change liftResult id (resolveWithFuel witnessSingleRootGraph 1#u8 witnessSingleRootDL 0#u8 1 0#u8) = _
    unfold resolveWithFuel
    simp only [u8_val_0, hdl0, zero_bne_no_landlord, ↓reduceIte,
      show (0#u8 : Std.U8) < 1#u8 by decide, bne_self_eq_false, liftResult, id_eq]

private theorem witness_inherit_pol :
    supervision.validate_policy witnessInheritGraph = ok (.Ok ()) := by
  rw [validate_policy_eq]
  have hv : validatePolicySpec witnessInheritGraph = .ok () := by
    have hsup0 : arrGet witnessInheritGraph.supervisors 0 = types.NO_SEAT := by
      rw [witnessInheritGraph, arrGet_set_ne _ _ 0 _ (by simp)]
      exact arrGet_repeat types.NO_SEAT 0 (by simp)
    have hsup1 : arrGet witnessInheritGraph.supervisors 1 = 0#u8 := by
      simpa [witnessInheritGraph] using arrGet_set_eq (Array.repeat 64#usize types.NO_SEAT) 1#usize 0#u8 (by simp)
    have hobs0 : arrGet witnessInheritGraph.observe_grants 0 = 0#u64 := by
      rw [witnessInheritGraph, arrGet_set_ne _ _ 0 _ (by simp)]
      exact arrGet_repeat 0#u64 0 (by simp)
    have hobs1 : arrGet witnessInheritGraph.observe_grants 1 = 1#u64 := by
      simpa [witnessInheritGraph] using arrGet_set_eq (Array.repeat 64#usize 0#u64) 1#usize 1#u64 (by simp)
    have hmsg0 : arrGet witnessInheritGraph.message_grants 0 = 0#u64 := hobs0
    have hmsg1 : arrGet witnessInheritGraph.message_grants 1 = 1#u64 := hobs1
    have hgw0 : arrGet witnessInheritGraph.gateway_target 0 = types.NO_SEAT :=
      arrGet_repeat types.NO_SEAT 0 (by simp)
    have hgw1 : arrGet witnessInheritGraph.gateway_target 1 = types.NO_SEAT :=
      arrGet_repeat types.NO_SEAT 1 (by simp)
    have hmask0 : (0#u64 &&& ~~~validSeatMask 2) = 0#u64 := by decide
    have hmask1 : (1#u64 &&& ~~~validSeatMask 2) = 0#u64 := by decide
    have hgb : grantBoundsOk witnessInheritGraph.observe_grants
        witnessInheritGraph.message_grants (~~~validSeatMask 2) 2 0 = true := by
      unfold grantBoundsOk; simp only [show (0 : Nat) < 2 by decide, ↓reduceDIte, hobs0, hmsg0, hmask0,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold grantBoundsOk; simp only [show (1 : Nat) < 2 by decide, ↓reduceDIte, hobs1, hmsg1, hmask1,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold grantBoundsOk; simp
    have hcb : checkSupBoundsVerdict 2#u8 witnessInheritGraph.supervisors = .ok () := by
      unfold checkSupBoundsVerdict checkSupBoundsSpec
      simp only [u8_val_2, show ¬ ((2 : Nat) = 0 ∨ 2 > 64) by decide, ↓reduceIte,
        show (0 : Nat) < 2 by decide, ↓reduceDIte, hsup0, no_seat_val,
        ne_eq, not_true_eq_false, false_and, show ¬ (255 : Nat) = 0 by decide]
      unfold checkSupBoundsSpec
      simp only [show (1 : Nat) < 2 by decide, ↓reduceDIte, ↓reduceIte, hsup1, u8_val_0,
        show ¬ ((0 : Nat) ≠ 255 ∧ 0 ≥ 2) by decide, show ¬ (0 : Nat) = 1 by decide]
      unfold checkSupBoundsSpec; simp
    have hw0 : walkToRootVerdict 2#u8 witnessInheritGraph.supervisors 0#u8 = .ok 1#u8 :=
      walkToRootVerdict_root 2#u8 witnessInheritGraph.supervisors 0#u8
        (by decide) (by decide) (by decide) hsup0
    have hw1 : walkToRootVerdict 2#u8 witnessInheritGraph.supervisors 1#u8 = .ok 2#u8 :=
      walkToRootVerdict_one_hop 2#u8 witnessInheritGraph.supervisors 1#u8 0#u8
        (by decide) (by decide) (by decide) (by decide) hsup1 zero_ne_no_seat (by decide) hsup0
    have hca : checkSupAcyclicVerdict 2#u8 witnessInheritGraph.supervisors = .ok () := by
      unfold checkSupAcyclicVerdict
      simp only [u8_val_2, show ¬ ((2 : Nat) = 0 ∨ 2 > 64) by decide, ↓reduceIte]
      rw [checkSupAcyclicSpec_step 2#u8 witnessInheritGraph.supervisors 0 (by decide) 1#u8
        (by rw [pack_u8_0]; exact hw0)]
      change checkSupAcyclicSpec 2#u8 witnessInheritGraph.supervisors (.ok ()) 1 = .ok ()
      rw [checkSupAcyclicSpec_step 2#u8 witnessInheritGraph.supervisors 1 (by decide) 2#u8
        (by rw [pack_u8_1]; exact hw1)]
      unfold checkSupAcyclicSpec; simp
    have hsup : validateSupervisionSpec 2#u8 witnessInheritGraph.supervisors = .ok () := by
      unfold validateSupervisionSpec
      simp only [u8_val_2, show ¬ ((2 : Nat) = 0 ∨ 2 > 64) by decide, ↓reduceIte, hcb, hca]
    have hmo : msgImpliesObsOk witnessInheritGraph.observe_grants
        witnessInheritGraph.message_grants 2 0 = true := by
      have hz0 : (0#u64 &&& ~~~0#u64) = 0#u64 := by decide
      have hz1 : (1#u64 &&& ~~~1#u64) = 0#u64 := by decide
      unfold msgImpliesObsOk; simp only [show (0 : Nat) < 2 by decide, ↓reduceDIte, hobs0, hmsg0, hz0,
        beq_self_eq_true, Bool.true_and]
      unfold msgImpliesObsOk; simp only [show (1 : Nat) < 2 by decide, ↓reduceDIte, hobs1, hmsg1, hz1,
        beq_self_eq_true, Bool.true_and]
      unfold msgImpliesObsOk; simp
    have hgr : guestRulesOk 2#u8 witnessInheritGraph.supervisors 0#u64 0#u64
        witnessInheritGraph.observe_grants witnessInheritGraph.message_grants
        witnessInheritGraph.gateway_target 0#u64 2 0 = true := by
      unfold guestRulesOk guestRuleAtBool
      simp only [show (0 : Nat) < 2 by decide, ↓reduceDIte, hsup0, hgw0, bitAt_zero,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold guestRulesOk guestRuleAtBool
      simp only [show (1 : Nat) < 2 by decide, ↓reduceDIte, hsup1, hgw1, bitAt_zero, zero_bne_no_seat,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold guestRulesOk; simp
    have hsa : supAuthOk witnessInheritGraph.supervisors 0#u64
        witnessInheritGraph.observe_grants witnessInheritGraph.message_grants 0#u64 2 0 = true := by
      have hb1 : bitAt 1#u64 0 = true := by decide
      unfold supAuthOk supAuthAtBool
      simp only [show (0 : Nat) < 2 by decide, ↓reduceDIte, hsup0, bitAt_zero, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.true_and]
      unfold supAuthOk supAuthAtBool
      simp only [show (1 : Nat) < 2 by decide, ↓reduceDIte, hsup1, hobs1, hmsg1, u8_val_0,
        bitAt_zero, Bool.or_self, Bool.false_eq_true, ↓reduceIte, zero_bne_no_seat, Bool.not_false,
        hb1, Bool.and_self, Bool.true_and]
      unfold supAuthOk; simp
    have hgg : (0#u64 &&& 0#u64) = 0#u64 := by decide
    have hsc2 : witnessInheritGraph.seat_count = 2#u8 := rfl
    have hig2 : witnessInheritGraph.is_guest = 0#u64 := rfl
    have hgw2 : witnessInheritGraph.is_gateway = 0#u64 := rfl
    have hrv2 : witnessInheritGraph.revoked_mask = 0#u64 := rfl
    unfold validatePolicySpec
    simp only [hsc2, hig2, hgw2, hrv2, u8_val_2, show ¬ ((2 : Nat) = 0 ∨ 2 > 64) by decide,
      ↓reduceIte, hmask0, ne_eq, not_true_eq_false, or_self, hgb, hsup, hmo, hgg, hgr, hsa,
      Bool.not_true, Bool.false_eq_true]
  rw [hv]; rfl

private theorem witness_inherit_ok :
    landlord.validate_landlords witnessInheritGraph 1#u8 witnessSingleRootDL = ok (.Ok ()) ∧
    landlord.resolve_effective_landlord witnessInheritGraph 1#u8 witnessSingleRootDL 1#u8 =
      ok (.Ok { landlord := 0#u8, source_seat := 0#u8, inherited := true }) := by
  have hdl0 : arrGet witnessSingleRootDL 0 = 0#u8 := by
    rw [witnessSingleRootDL]
    simpa using arrGet_set_eq (Array.repeat 64#usize types.NO_LANDLORD) 0#usize 0#u8 (by simp)
  have hdlPos : ∀ i, 1 ≤ i → i < 64 → arrGet witnessSingleRootDL i = types.NO_LANDLORD := by
    intro i hi1 hi64
    rw [witnessSingleRootDL, arrGet_set_ne _ _ i _ (by simp; omega)]
    exact arrGet_repeat types.NO_LANDLORD i (by simp; exact hi64)
  have hsup1 : arrGet witnessInheritGraph.supervisors 1 = 0#u8 := by
    simpa [witnessInheritGraph] using arrGet_set_eq (Array.repeat 64#usize types.NO_SEAT) 1#usize 0#u8 (by simp)
  have hres1 : landlord.resolve_effective_landlord witnessInheritGraph 1#u8 witnessSingleRootDL 1#u8 =
      ok (.Ok { landlord := 0#u8, source_seat := 0#u8, inherited := true }) := by
    have hact1 : ActiveSeat witnessInheritGraph (1#u8).val :=
      ⟨by decide, by decide, by decide, by simp [witnessInheritGraph]⟩
    rw [resolve_effective_landlord_eq_fuel witnessInheritGraph 1#u8 witnessSingleRootDL 1#u8 hact1 (by decide)]
    change liftResult id (resolveWithFuel witnessInheritGraph 1#u8 witnessSingleRootDL 1#u8 2 1#u8) = _
    have hdl1 : arrGet witnessSingleRootDL 1 = types.NO_LANDLORD := hdlPos 1 (Nat.le_refl 1) (by omega)
    have higI : witnessInheritGraph.is_guest = 0#u64 := rfl
    have hrvI : witnessInheritGraph.revoked_mask = 0#u64 := rfl
    have hscI : witnessInheritGraph.seat_count = 2#u8 := rfl
    unfold resolveWithFuel
    simp only [u8_val_1, hdl1, bne_self_eq_false, higI, hrvI, hscI, hsup1, bitAt_zero,
      Bool.false_eq_true, ↓reduceIte, zero_ne_no_seat, u8_val_0, u8_val_2,
      show ¬ (0 : Nat) ≥ 2 by decide, show (0#u8 : Std.U8) ≠ 1#u8 by decide]
    unfold resolveWithFuel
    simp only [u8_val_0, hdl0, zero_bne_no_landlord, ↓reduceIte,
      show (0#u8 : Std.U8) < 1#u8 by decide, show (0#u8 != 1#u8) = true by decide,
      liftResult, id_eq]
  refine ⟨?_, hres1⟩
  apply (landlord_total_accountability_iff witnessInheritGraph 1#u8 witnessSingleRootDL).mpr
  refine ⟨witness_inherit_pol, by decide, ?_, fun i hi1 hi64 => hdlPos i (by change 2 ≤ i at hi1; omega) hi64, ?_⟩
  · intro i hi
    have hi2 : i < 2 := by simpa [witnessInheritGraph] using hi
    by_cases hi0 : i = 0
    · subst hi0; right; rw [hdl0]; decide
    · left; exact hdlPos i (by omega) (by omega)
  · intro s hact
    have hlt : s.val < 2 := by simpa [witnessInheritGraph] using hact.2.2.1
    by_cases hs0 : s.val = 0
    · have hse : s = 0#u8 := UScalar.eq_of_val_eq (by change s.val = 0; exact hs0); subst hse
      refine ⟨{ landlord := 0#u8, source_seat := 0#u8, inherited := false }, ?_, by decide,
        fun h => by simp [witnessInheritGraph] at h⟩
      rw [resolve_effective_landlord_eq_fuel witnessInheritGraph 1#u8 witnessSingleRootDL 0#u8 hact (by decide)]
      change liftResult id (resolveWithFuel witnessInheritGraph 1#u8 witnessSingleRootDL 0#u8 2 0#u8) = _
      unfold resolveWithFuel
      simp only [u8_val_0, hdl0, zero_bne_no_landlord, ↓reduceIte,
        show (0#u8 : Std.U8) < 1#u8 by decide, bne_self_eq_false, liftResult, id_eq]
    · have hse : s = 1#u8 := UScalar.eq_of_val_eq (by change s.val = 1; omega); subst hse
      exact ⟨{ landlord := 0#u8, source_seat := 0#u8, inherited := true }, hres1, by decide,
        fun h => by simp [witnessInheritGraph] at h⟩

private theorem witness_guest_pol :
    supervision.validate_policy witnessGuestGraph = ok (.Ok ()) := by
  rw [validate_policy_eq]
  have hv : validatePolicySpec witnessGuestGraph = .ok () := by
    have hsup0 : arrGet witnessGuestGraph.supervisors 0 = types.NO_SEAT := by
      rw [witnessGuestGraph, arrGet_set_ne _ _ 0 _ (by simp), arrGet_set_ne _ _ 0 _ (by simp)]
      exact arrGet_repeat types.NO_SEAT 0 (by simp)
    have hsup1 : arrGet witnessGuestGraph.supervisors 1 = 0#u8 := by
      rw [witnessGuestGraph, arrGet_set_ne _ _ 1 _ (by simp)]
      simpa using arrGet_set_eq (Array.repeat 64#usize types.NO_SEAT) 1#usize 0#u8 (by simp)
    have hsup2 : arrGet witnessGuestGraph.supervisors 2 = 0#u8 := by
      simpa [witnessGuestGraph] using
        arrGet_set_eq ((Array.repeat 64#usize types.NO_SEAT).set 1#usize 0#u8) 2#usize 0#u8 (by simp)
    have hobs0 : arrGet witnessGuestGraph.observe_grants 0 = 0#u64 := by
      rw [witnessGuestGraph, arrGet_set_ne _ _ 0 _ (by simp), arrGet_set_ne _ _ 0 _ (by simp)]
      exact arrGet_repeat 0#u64 0 (by simp)
    have hobs1 : arrGet witnessGuestGraph.observe_grants 1 = 1#u64 := by
      rw [witnessGuestGraph, arrGet_set_ne _ _ 1 _ (by simp)]
      simpa using arrGet_set_eq (Array.repeat 64#usize 0#u64) 1#usize 1#u64 (by simp)
    have hobs2 : arrGet witnessGuestGraph.observe_grants 2 = 2#u64 := by
      simpa [witnessGuestGraph] using
        arrGet_set_eq ((Array.repeat 64#usize 0#u64).set 1#usize 1#u64) 2#usize 2#u64 (by simp)
    have hmsg0 : arrGet witnessGuestGraph.message_grants 0 = 0#u64 := hobs0
    have hmsg1 : arrGet witnessGuestGraph.message_grants 1 = 1#u64 := hobs1
    have hmsg2 : arrGet witnessGuestGraph.message_grants 2 = 2#u64 := hobs2
    have hgw0 : arrGet witnessGuestGraph.gateway_target 0 = types.NO_SEAT := by
      rw [witnessGuestGraph, arrGet_set_ne _ _ 0 _ (by simp)]
      exact arrGet_repeat types.NO_SEAT 0 (by simp)
    have hgw1 : arrGet witnessGuestGraph.gateway_target 1 = types.NO_SEAT := by
      rw [witnessGuestGraph, arrGet_set_ne _ _ 1 _ (by simp)]
      exact arrGet_repeat types.NO_SEAT 1 (by simp)
    have hgw2 : arrGet witnessGuestGraph.gateway_target 2 = 1#u8 := by
      simpa [witnessGuestGraph] using
        arrGet_set_eq (Array.repeat 64#usize types.NO_SEAT) 2#usize 1#u8 (by simp)
    have hm0 : (0#u64 &&& ~~~validSeatMask 3) = 0#u64 := by decide
    have hm1 : (1#u64 &&& ~~~validSeatMask 3) = 0#u64 := by decide
    have hm2 : (2#u64 &&& ~~~validSeatMask 3) = 0#u64 := by decide
    have hm4 : (4#u64 &&& ~~~validSeatMask 3) = 0#u64 := by decide
    have hgg : (4#u64 &&& 2#u64) = 0#u64 := by decide
    have hgb : grantBoundsOk witnessGuestGraph.observe_grants
        witnessGuestGraph.message_grants (~~~validSeatMask 3) 3 0 = true := by
      unfold grantBoundsOk; simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte, hobs0, hmsg0, hm0,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold grantBoundsOk; simp only [show (1 : Nat) < 3 by decide, ↓reduceDIte, hobs1, hmsg1, hm1,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold grantBoundsOk; simp only [show (2 : Nat) < 3 by decide, ↓reduceDIte, hobs2, hmsg2, hm2,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold grantBoundsOk; simp
    have hcb : checkSupBoundsVerdict 3#u8 witnessGuestGraph.supervisors = .ok () := by
      unfold checkSupBoundsVerdict checkSupBoundsSpec
      simp only [u8_val_3, show ¬ ((3 : Nat) = 0 ∨ 3 > 64) by decide, ↓reduceIte,
        show (0 : Nat) < 3 by decide, ↓reduceDIte, hsup0, no_seat_val,
        ne_eq, not_true_eq_false, false_and, show ¬ (255 : Nat) = 0 by decide]
      unfold checkSupBoundsSpec
      simp only [show (1 : Nat) < 3 by decide, ↓reduceDIte, ↓reduceIte, hsup1, u8_val_0,
        show ¬ ((0 : Nat) ≠ 255 ∧ 0 ≥ 3) by decide, show ¬ (0 : Nat) = 1 by decide]
      unfold checkSupBoundsSpec
      simp only [show (2 : Nat) < 3 by decide, ↓reduceDIte, ↓reduceIte, hsup2, u8_val_0,
        show ¬ ((0 : Nat) ≠ 255 ∧ 0 ≥ 3) by decide, show ¬ (0 : Nat) = 2 by decide]
      unfold checkSupBoundsSpec; simp
    have hw0 : walkToRootVerdict 3#u8 witnessGuestGraph.supervisors 0#u8 = .ok 1#u8 :=
      walkToRootVerdict_root 3#u8 witnessGuestGraph.supervisors 0#u8
        (by decide) (by decide) (by decide) hsup0
    have hw1 : walkToRootVerdict 3#u8 witnessGuestGraph.supervisors 1#u8 = .ok 2#u8 :=
      walkToRootVerdict_one_hop 3#u8 witnessGuestGraph.supervisors 1#u8 0#u8
        (by decide) (by decide) (by decide) (by decide) hsup1 zero_ne_no_seat (by decide) hsup0
    have hw2 : walkToRootVerdict 3#u8 witnessGuestGraph.supervisors 2#u8 = .ok 2#u8 :=
      walkToRootVerdict_one_hop 3#u8 witnessGuestGraph.supervisors 2#u8 0#u8
        (by decide) (by decide) (by decide) (by decide) hsup2 zero_ne_no_seat (by decide) hsup0
    have hca : checkSupAcyclicVerdict 3#u8 witnessGuestGraph.supervisors = .ok () := by
      unfold checkSupAcyclicVerdict
      simp only [u8_val_3, show ¬ ((3 : Nat) = 0 ∨ 3 > 64) by decide, ↓reduceIte]
      rw [checkSupAcyclicSpec_step 3#u8 witnessGuestGraph.supervisors 0 (by decide) 1#u8
        (by rw [pack_u8_0]; exact hw0)]
      change checkSupAcyclicSpec 3#u8 witnessGuestGraph.supervisors (.ok ()) 1 = .ok ()
      rw [checkSupAcyclicSpec_step 3#u8 witnessGuestGraph.supervisors 1 (by decide) 2#u8
        (by rw [pack_u8_1]; exact hw1)]
      change checkSupAcyclicSpec 3#u8 witnessGuestGraph.supervisors (.ok ()) 2 = .ok ()
      rw [checkSupAcyclicSpec_step 3#u8 witnessGuestGraph.supervisors 2 (by decide) 2#u8
        (by rw [pack_u8_2]; exact hw2)]
      unfold checkSupAcyclicSpec; simp
    have hsup : validateSupervisionSpec 3#u8 witnessGuestGraph.supervisors = .ok () := by
      unfold validateSupervisionSpec
      simp only [u8_val_3, show ¬ ((3 : Nat) = 0 ∨ 3 > 64) by decide, ↓reduceIte, hcb, hca]
    have hmo : msgImpliesObsOk witnessGuestGraph.observe_grants
        witnessGuestGraph.message_grants 3 0 = true := by
      have hz0 : (0#u64 &&& ~~~0#u64) = 0#u64 := by decide
      have hz1 : (1#u64 &&& ~~~1#u64) = 0#u64 := by decide
      have hz2 : (2#u64 &&& ~~~2#u64) = 0#u64 := by decide
      unfold msgImpliesObsOk; simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte, hobs0, hmsg0, hz0,
        beq_self_eq_true, Bool.true_and]
      unfold msgImpliesObsOk; simp only [show (1 : Nat) < 3 by decide, ↓reduceDIte, hobs1, hmsg1, hz1,
        beq_self_eq_true, Bool.true_and]
      unfold msgImpliesObsOk; simp only [show (2 : Nat) < 3 by decide, ↓reduceDIte, hobs2, hmsg2, hz2,
        beq_self_eq_true, Bool.true_and]
      unfold msgImpliesObsOk; simp
    have hgr : guestRulesOk 3#u8 witnessGuestGraph.supervisors 4#u64 2#u64
        witnessGuestGraph.observe_grants witnessGuestGraph.message_grants
        witnessGuestGraph.gateway_target 0#u64 3 0 = true := by
      have hg40 : bitAt 4#u64 0 = false := by decide
      have hg41 : bitAt 4#u64 1 = false := by decide
      have hg42 : bitAt 4#u64 2 = true := by decide
      have hgw21 : bitAt 2#u64 1 = true := by decide
      have hbm1 : bitOfMask 1 = 2#u64 := by decide
      have hne12 : (1#u8 != pack (ty := .U8) 2) = true := by rw [pack_u8_2]; decide
      unfold guestRulesOk guestRuleAtBool
      simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte, hsup0, hgw0, hg40, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.true_and]
      unfold guestRulesOk guestRuleAtBool
      simp only [show (1 : Nat) < 3 by decide, ↓reduceDIte, hsup1, hgw1, u8_val_0, hg40, hg41,
        zero_bne_no_seat, Bool.not_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Bool.and_self, Bool.true_and]
      unfold guestRulesOk guestRuleAtBool
      simp only [show (2 : Nat) < 3 by decide, ↓reduceDIte, hsup2, hgw2, hobs2, hmsg2, u8_val_0,
        u8_val_1, u8_val_3, hg40, hg42, zero_bne_no_seat, bitAt_zero, hgw21, hbm1, hne12,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self,
        Bool.true_and, show (1 : Nat) < 3 by decide, decide_true]
      unfold guestRulesOk; simp
    have hsa : supAuthOk witnessGuestGraph.supervisors 4#u64
        witnessGuestGraph.observe_grants witnessGuestGraph.message_grants 0#u64 3 0 = true := by
      have hg40 : bitAt 4#u64 0 = false := by decide
      have hg41 : bitAt 4#u64 1 = false := by decide
      have hg42 : bitAt 4#u64 2 = true := by decide
      have hb10 : bitAt 1#u64 0 = true := by decide
      unfold supAuthOk supAuthAtBool
      simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte, hsup0, bitAt_zero, hg40, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.true_and]
      unfold supAuthOk supAuthAtBool
      simp only [show (1 : Nat) < 3 by decide, ↓reduceDIte, hsup1, hobs1, hmsg1, u8_val_0,
        bitAt_zero, hg41, Bool.or_self, Bool.false_eq_true, ↓reduceIte, zero_bne_no_seat,
        Bool.not_false, hb10, Bool.and_self, Bool.true_and]
      unfold supAuthOk supAuthAtBool
      simp only [show (2 : Nat) < 3 by decide, ↓reduceDIte, bitAt_zero, hg42, Bool.false_or,
        ↓reduceIte, Bool.true_and]
      unfold supAuthOk; simp
    have hsc3 : witnessGuestGraph.seat_count = 3#u8 := rfl
    have hig3 : witnessGuestGraph.is_guest = 4#u64 := rfl
    have hgw3 : witnessGuestGraph.is_gateway = 2#u64 := rfl
    have hrv3 : witnessGuestGraph.revoked_mask = 0#u64 := rfl
    unfold validatePolicySpec
    simp only [hsc3, hig3, hgw3, hrv3, u8_val_3, show ¬ ((3 : Nat) = 0 ∨ 3 > 64) by decide,
      ↓reduceIte, hm0, hm2, hm4, ne_eq, not_true_eq_false, or_self, hgb, hsup, hmo, hgg, hgr, hsa,
      Bool.not_true, Bool.false_eq_true]
  rw [hv]; rfl

private theorem witness_guest_ok :
    landlord.validate_landlords witnessGuestGraph 2#u8 witnessGuestDL = ok (.Ok ()) := by
  have hdl0 : arrGet witnessGuestDL 0 = 0#u8 := by
    rw [witnessGuestDL, arrGet_set_ne _ _ 0 _ (by simp)]
    simpa using arrGet_set_eq (Array.repeat 64#usize types.NO_LANDLORD) 0#usize 0#u8 (by simp)
  have hdl1 : arrGet witnessGuestDL 1 = types.NO_LANDLORD := by
    rw [witnessGuestDL, arrGet_set_ne _ _ 1 _ (by simp), arrGet_set_ne _ _ 1 _ (by simp)]
    exact arrGet_repeat types.NO_LANDLORD 1 (by simp)
  have hdl2 : arrGet witnessGuestDL 2 = 1#u8 := by
    simpa [witnessGuestDL] using
      arrGet_set_eq ((Array.repeat 64#usize types.NO_LANDLORD).set 0#usize 0#u8) 2#usize 1#u8 (by simp)
  have hdlHi : ∀ i, 3 ≤ i → i < 64 → arrGet witnessGuestDL i = types.NO_LANDLORD := by
    intro i hi3 hi64
    rw [witnessGuestDL, arrGet_set_ne _ _ i _ (by simp; omega), arrGet_set_ne _ _ i _ (by simp; omega)]
    exact arrGet_repeat types.NO_LANDLORD i (by simp; exact hi64)
  have hsup1 : arrGet witnessGuestGraph.supervisors 1 = 0#u8 := by
    rw [witnessGuestGraph, arrGet_set_ne _ _ 1 _ (by simp)]
    simpa using arrGet_set_eq (Array.repeat 64#usize types.NO_SEAT) 1#usize 0#u8 (by simp)
  have hg40 : bitAt 4#u64 0 = false := by decide
  have hg41 : bitAt 4#u64 1 = false := by decide
  apply (landlord_total_accountability_iff witnessGuestGraph 2#u8 witnessGuestDL).mpr
  refine ⟨witness_guest_pol, by decide, ?_, fun i hi3 hi64 => hdlHi i hi3 hi64, ?_⟩
  · intro i hi
    have hi3 : i < 3 := by simpa [witnessGuestGraph] using hi
    by_cases h0 : i = 0
    · subst h0; right; rw [hdl0]; decide
    · by_cases h1 : i = 1
      · subst h1; left; exact hdl1
      · have h2 : i = 2 := by omega
        subst h2; right; rw [hdl2]; decide
  · intro s hact
    have hlt : s.val < 3 := by simpa [witnessGuestGraph] using hact.2.2.1
    by_cases hs0 : s.val = 0
    · have hse : s = 0#u8 := UScalar.eq_of_val_eq (by change s.val = 0; exact hs0); subst hse
      refine ⟨{ landlord := 0#u8, source_seat := 0#u8, inherited := false }, ?_, by decide,
        fun h => by simp [witnessGuestGraph, hg40] at h⟩
      rw [resolve_effective_landlord_eq_fuel witnessGuestGraph 2#u8 witnessGuestDL 0#u8 hact (by decide)]
      change liftResult id (resolveWithFuel witnessGuestGraph 2#u8 witnessGuestDL 0#u8 3 0#u8) = _
      unfold resolveWithFuel
      simp only [u8_val_0, hdl0, zero_bne_no_landlord, ↓reduceIte,
        show (0#u8 : Std.U8) < 2#u8 by decide, bne_self_eq_false, liftResult, id_eq]
    · by_cases hs1 : s.val = 1
      · have hse : s = 1#u8 := UScalar.eq_of_val_eq (by change s.val = 1; exact hs1); subst hse
        refine ⟨{ landlord := 0#u8, source_seat := 0#u8, inherited := true }, ?_, by decide,
          fun h => by simp [witnessGuestGraph, hg41] at h⟩
        rw [resolve_effective_landlord_eq_fuel witnessGuestGraph 2#u8 witnessGuestDL 1#u8 hact (by decide)]
        change liftResult id (resolveWithFuel witnessGuestGraph 2#u8 witnessGuestDL 1#u8 3 1#u8) = _
        have higG : witnessGuestGraph.is_guest = 4#u64 := rfl
        have hrvG : witnessGuestGraph.revoked_mask = 0#u64 := rfl
        have hscG : witnessGuestGraph.seat_count = 3#u8 := rfl
        unfold resolveWithFuel
        simp only [u8_val_1, hdl1, bne_self_eq_false, higG, hrvG, hscG, hsup1, hg41,
          Bool.false_eq_true, ↓reduceIte, zero_ne_no_seat, u8_val_0, u8_val_3,
          show ¬ (0 : Nat) ≥ 3 by decide, show (0#u8 : Std.U8) ≠ 1#u8 by decide, bitAt_zero]
        unfold resolveWithFuel
        simp only [u8_val_0, hdl0, zero_bne_no_landlord, ↓reduceIte,
          show (0#u8 : Std.U8) < 2#u8 by decide, show (0#u8 != 1#u8) = true by decide,
          liftResult, id_eq]
      · have hse : s = 2#u8 := UScalar.eq_of_val_eq (by change s.val = 2; omega); subst hse
        refine ⟨{ landlord := 1#u8, source_seat := 2#u8, inherited := false }, ?_, by decide,
          fun _ => ⟨rfl, rfl⟩⟩
        rw [resolve_effective_landlord_eq_fuel witnessGuestGraph 2#u8 witnessGuestDL 2#u8 hact (by decide)]
        change liftResult id (resolveWithFuel witnessGuestGraph 2#u8 witnessGuestDL 2#u8 3 2#u8) = _
        unfold resolveWithFuel
        simp only [u8_val_2, hdl2, one_bne_no_landlord, ↓reduceIte,
          show (1#u8 : Std.U8) < 2#u8 by decide, bne_self_eq_false, liftResult, id_eq]

/-- `CP-SUP-005`: Operational model equality, biconditional total landlord accountability,
precedence-aware exact error refusals (`PolicyCorrupt`, `LandlordUnknown`, `LandlordMissing`),
and concrete positive acceptance witnesses (single root, 2-seat inheritance, guest+gateway). -/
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
    landlord.validate_landlords witnessGuestGraph 2#u8 witnessGuestDL = ok (.Ok ()) := by
  have hpol_spec : supervision.validate_policy g = ok (.Ok ()) → validatePolicySpec g = .ok () := by
    intro hpol
    rw [validate_policy_eq] at hpol
    cases hx : validatePolicySpec g with
    | error e => rw [hx] at hpol; simp [liftResult] at hpol
    | ok u => cases u; rfl
  have hmiss_exact :
      supervision.validate_policy g = ok (.Ok ()) → lc.val ≤ 64 →
      (∀ k, k < g.seat_count.val →
        arrGet dl k = types.NO_LANDLORD ∨ (arrGet dl k).val < lc.val) →
      (∀ k, g.seat_count.val ≤ k → k < 64 → arrGet dl k = types.NO_LANDLORD) →
      ∀ target : Std.U8, ActiveSeat g target.val →
        (∀ k : Std.U8, k.val < target.val → ActiveSeat g k.val →
          ∃ r, landlord.resolve_effective_landlord g lc dl k = ok (.Ok r)) →
        landlord.resolve_effective_landlord g lc dl target = ok (.Err .LandlordMissing) →
        landlord.validate_landlords g lc dl = ok (.Err .LandlordMissing) := by
    intro hpol hlc64 hlow hhigh target hact hprev hmiss
    have hvp := hpol_spec hpol
    have hwp := validate_policy_walk_props g hpol
    have hsc1 : 1 ≤ g.seat_count.val := hwp.acyclic.1.1
    have hsc64 : g.seat_count.val ≤ 64 := hwp.acyclic.1.2.1
    have hscOk : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hlNotGt : ¬ lc.val > 64 := by omega
    have hec0 : checkDirectLandlordTableSpec g.seat_count.val lc.val dl 0#u8 0 = 0#u8 :=
      (checkDirectTableSpec_zero_iff g.seat_count.val lc.val dl 64 0 (by omega)).mpr
        ⟨fun k _ hk _ => hlow k hk, fun k _ hk1 hk2 => hhigh k hk1 hk2⟩
    have htOk : checkDirectLandlordTableVerdict g.seat_count lc dl = .ok () := by
      unfold checkDirectLandlordTableVerdict
      simp [hscOk, hlNotGt, hec0]
    have herrSpec : resolveEffectiveLandlordSpec g lc dl (pack target.val) = .error .LandlordMissing := by
      rw [pack_self]
      rw [resolve_effective_landlord_eq] at hmiss
      cases hx : resolveEffectiveLandlordSpec g lc dl target with
      | ok r => rw [hx] at hmiss; simp [liftResult] at hmiss
      | error e =>
        rw [hx] at hmiss
        simp only [liftResult, Result.ok.injEq, core.result.Result.Err.injEq] at hmiss
        rw [hmiss]
    have hprevSpec : ∀ k, 0 ≤ k → k < target.val → bitAt g.revoked_mask k = false →
        ∃ r, resolveEffectiveLandlordSpec g lc dl (pack k) = .ok r := by
      intro k _ hkt hrev
      have hpk : (pack (ty := .U8) k).val = k := pack_u8_val (by have := hact.2.2.1; omega)
      have hactK : ActiveSeat g (pack (ty := .U8) k).val :=
        ⟨hsc1, hsc64, by rw [hpk]; have := hact.2.2.1; omega, by rw [hpk]; exact hrev⟩
      obtain ⟨r, hr⟩ := hprev (pack k) (by rw [hpk]; exact hkt) hactK
      rw [resolve_effective_landlord_eq] at hr
      cases hx : resolveEffectiveLandlordSpec g lc dl (pack k) with
      | error e => rw [hx] at hr; simp [liftResult] at hr
      | ok r' => exact ⟨r', rfl⟩
    have haErr : checkAllActiveLandlordsVerdict g lc dl = .error .LandlordMissing := by
      unfold checkAllActiveLandlordsVerdict
      simp only [hscOk, ↓reduceIte]
      exact checkAllActiveSpec_first_err g lc dl g.seat_count.val 0 target.val .LandlordMissing
        (by omega) (Nat.zero_le target.val) hact.2.2.1 hprevSpec hact.2.2.2 herrSpec
    rw [validate_landlords_eq]
    unfold validateLandlordsSpec
    rw [hvp]
    simp [hlNotGt, htOk, haErr, liftResult]
  refine ⟨validate_landlords_eq g lc dl, landlord_total_accountability_iff g lc dl, ?_, ?_, ?_,
    hmiss_exact, ?_, ?_, witness_single_root_ok, witness_inherit_ok.1, witness_inherit_ok.2,
    witness_guest_ok⟩
  · intro hpol hgt
    rw [validate_landlords_eq]
    unfold validateLandlordsSpec
    rw [hpol_spec hpol]
    simp [hgt, liftResult]
  · intro hpol hlc64 target htsc hprev hne hge
    have hvp := hpol_spec hpol
    have hwp := validate_policy_walk_props g hpol
    have hsc1 : 1 ≤ g.seat_count.val := hwp.acyclic.1.1
    have hsc64 : g.seat_count.val ≤ 64 := hwp.acyclic.1.2.1
    have hscOk : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hlNotGt : ¬ lc.val > 64 := by omega
    have hec1 : checkDirectLandlordTableSpec g.seat_count.val lc.val dl 0#u8 0 = 1#u8 :=
      checkDirectTableSpec_first_unknown g.seat_count.val lc.val dl 64 0 target
        (by omega) (Nat.zero_le target) htsc hsc64 (fun k _ hkt => hprev k hkt) hne hge
    have htErr : checkDirectLandlordTableVerdict g.seat_count lc dl = .error .LandlordUnknown := by
      unfold checkDirectLandlordTableVerdict
      simp [hscOk, hlNotGt, hec1]
    rw [validate_landlords_eq]
    unfold validateLandlordsSpec
    rw [hvp]
    simp [hlNotGt, htErr, liftResult]
  · intro hpol hlc64 hlow target hscT ht64 hhi hne
    have hvp := hpol_spec hpol
    have hwp := validate_policy_walk_props g hpol
    have hsc1 : 1 ≤ g.seat_count.val := hwp.acyclic.1.1
    have hsc64 : g.seat_count.val ≤ 64 := hwp.acyclic.1.2.1
    have hscOk : ¬ (g.seat_count.val = 0 ∨ g.seat_count.val > 64) := by omega
    have hlNotGt : ¬ lc.val > 64 := by omega
    have hec2 : checkDirectLandlordTableSpec g.seat_count.val lc.val dl 0#u8 0 = 2#u8 :=
      checkDirectTableSpec_first_trailing g.seat_count.val lc.val dl 64 0 target
        (by omega) (Nat.zero_le target) hscT ht64
        (fun k _ hk _ => hlow k hk) (fun k _ h1 h2 => hhi k h1 h2) hne
    have htErr : checkDirectLandlordTableVerdict g.seat_count lc dl = .error .PolicyCorrupt := by
      unfold checkDirectLandlordTableVerdict
      simp [hscOk, hlNotGt, hec2]
    rw [validate_landlords_eq]
    unfold validateLandlordsSpec
    rw [hvp]
    simp [hlNotGt, htErr, liftResult]
  · intro hpol hlc64 hlow hhigh s hact hgu hdNo hprev
    have hmiss := (landlord_inheritance_and_noninterference g lc dl s hpol hlc64 hact).2.2.2.1 hgu hdNo
    exact hmiss_exact hpol hlc64 hlow hhigh s hact hprev hmiss
  · intro s hact hgu hdNo hok
    have hv := (landlord_total_accountability_iff g lc dl).mp hok
    obtain ⟨r, hr, _, _⟩ := hv.2.2.2.2 s hact
    have hmiss := (landlord_inheritance_and_noninterference g lc dl s hv.1 hv.2.1 hact).2.2.2.1 hgu hdNo
    rw [hmiss] at hr
    simp only [Result.ok.injEq] at hr
    cases hr

end PulseCore.LandlordProofs
