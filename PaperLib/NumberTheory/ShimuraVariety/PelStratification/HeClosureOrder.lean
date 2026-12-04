module

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.EkedahlOort

/-!
# He's Twisted Conjugation, Bruhat Tableau Criterion, and PEL Weyl Representatives

This module develops He's twisted conjugation and closure order on Coxeter systems, the
Björner–Brenti tableau criterion for the symmetric group Bruhat order, and the unitary
Grassmannian and symplectic Weyl representatives parametrizing PEL Ekedahl–Oort strata

## Main declarations

- `PaperLib.CoxeterSystem.heAction`, `PaperLib.CoxeterSystem.heAction_one`,
  `PaperLib.CoxeterSystem.heAction_mul`,
  `PaperLib.CoxeterSystem.heAction_eq_twisted_conjugation`,
  `PaperLib.CoxeterSystem.heAction_inv_eq`, `PaperLib.CoxeterSystem.HeClosureLE`,
  `PaperLib.CoxeterSystem.HeClosureLE.of_bruhatLE`, `PaperLib.CoxeterSystem.heClosureLE_refl`,
  `PaperLib.CoxeterSystem.heClosureLE_iff_inv`,
  `PaperLib.CoxeterSystem.bruhatLE_of_inv_mul_eq_reflection_of_length_lt`
- `PaperLib.Equiv.Perm.bruhatRank`, `PaperLib.Equiv.Perm.bruhatLE_implies_bruhatRank_le`,
  `PaperLib.Equiv.Perm.bruhatLE_iff_bruhatRank_le`,
  `PaperLib.Equiv.Perm.isReflection_permCoxeterSystem_swap`, `PaperLib.Equiv.Perm.permLongest`,
  `PaperLib.Equiv.Perm.permLongest_mul_self`, `PaperLib.Equiv.Perm.isLongest_permLongest`
- `PaperLib.EkedahlOort.unitaryParabolicSet`, `PaperLib.EkedahlOort.IsUnitaryWeylRep`,
  `PaperLib.EkedahlOort.isUnitaryWeylRep_iff`, `PaperLib.EkedahlOort.unitaryParabolicLongest`,
  `PaperLib.EkedahlOort.unitaryParabolicLongest_mul_self`,
  `PaperLib.EkedahlOort.unitaryParabolicLongest_mem_parabolic`,
  `PaperLib.EkedahlOort.unitaryParabolicLongest_mul_simple_mul`,
  `PaperLib.EkedahlOort.unitaryWeylRep_conj_permLongest`
- `PaperLib.EkedahlOort.IsSymplecticWeylRep`,
  `PaperLib.EkedahlOort.symplecticWeylRep_eq_of_first_half`,
  `PaperLib.EkedahlOort.elementarySeqOfSymplecticWeylRep`,
  `PaperLib.EkedahlOort.symplecticWeylRepOfElementarySeq`,
  `PaperLib.EkedahlOort.symplecticWeylRepEquivElementarySeq`,
  `PaperLib.EkedahlOort.card_symplecticWeylRep`
-/

public section

/-! ### 1. General Coxeter He twisted conjugation and closure order -/

namespace PaperLib.CoxeterSystem

section HeAction

variable {W : Type*} [Group W]

/-- **He's twisted conjugation action** `h ·_{w₀J} w = h * w * w₀J * h⁻¹ * w₀J`. -/
@[expose]
def heAction (w₀J h w : W) : W := h * w * w₀J * h⁻¹ * w₀J

/-- Definitional unfolding of `PaperLib.CoxeterSystem.heAction`. -/
theorem heAction_def (w₀J h w : W) : heAction w₀J h w = h * w * w₀J * h⁻¹ * w₀J := rfl

/-- When `w₀J * w₀J = 1`, the identity acts trivially under `PaperLib.CoxeterSystem.heAction`. -/
@[simp, grind =]
theorem heAction_one {w₀J : W} (hw₀ : w₀J * w₀J = 1) (w : W) : heAction w₀J 1 w = w := by
  rw [heAction_def, one_mul, inv_one, mul_one, mul_assoc, hw₀, mul_one]

/-- When `w₀J * w₀J = 1`, `PaperLib.CoxeterSystem.heAction` defines a left group action on `W`. -/
theorem heAction_mul {w₀J : W} (hw₀ : w₀J * w₀J = 1) (h₁ h₂ w : W) :
    heAction w₀J (h₁ * h₂) w = heAction w₀J h₁ (heAction w₀J h₂ w) := by
  simp only [heAction_def, mul_inv_rev, mul_assoc]; rw [← mul_assoc w₀J w₀J, hw₀, one_mul]

/-- **Twisted conjugation identification.** For involutions `w₀`, `w₀_ψJ` with `x = w₀ * w₀_ψJ`
and `w₀J = w₀ * w₀_ψJ * w₀`, `h * w * x * (w₀ * h⁻¹ * w₀) * x⁻¹ = heAction w₀J h w`. -/
theorem heAction_eq_twisted_conjugation {w₀ w₀_ψJ x w₀J : W}
    (hw₀ : w₀ * w₀ = 1) (hw₀ψ : w₀_ψJ * w₀_ψJ = 1)
    (hx : x = w₀ * w₀_ψJ) (hw₀J : w₀J = w₀ * w₀_ψJ * w₀) (h w : W) :
    h * w * x * (w₀ * h⁻¹ * w₀) * x⁻¹ = heAction w₀J h w := by
  have h1 : w₀⁻¹ = w₀ := (eq_inv_of_mul_eq_one_left hw₀).symm
  have h2 : w₀_ψJ⁻¹ = w₀_ψJ := (eq_inv_of_mul_eq_one_left hw₀ψ).symm
  rw [hx, hw₀J, heAction_def, mul_inv_rev, h1, h2]; simp only [mul_assoc]

/-- **Inversion equivariance of `heAction`**:
`(heAction w₀J h w)⁻¹ = heAction w₀J (w₀J * h * w₀J) w⁻¹` when `w₀J * w₀J = 1`. -/
theorem heAction_inv_eq {w₀J : W} (hw₀ : w₀J * w₀J = 1) (h w : W) :
    (heAction w₀J h w)⁻¹ = heAction w₀J (w₀J * h * w₀J) w⁻¹ := by
  have h1 : w₀J⁻¹ = w₀J := (eq_inv_of_mul_eq_one_left hw₀).symm
  simp only [heAction_def, mul_inv_rev, inv_inv, h1, mul_assoc]
  rw [← mul_assoc w₀J w₀J, hw₀, one_mul, mul_one]

end HeAction

section HeClosure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **He's closure relation** on `cs`: `∃ h ∈ cs.parabolic J, cs.BruhatLE (heAction w₀J h w) w'`. -/
@[expose]
def HeClosureLE (J : Set B) (w₀J w w' : W) : Prop :=
  ∃ h ∈ cs.parabolic J, cs.BruhatLE (heAction w₀J h w) w'

/-- Characterization of `PaperLib.CoxeterSystem.HeClosureLE` by existence of a parabolic
conjugator. -/
@[grind =]
theorem heClosureLE_iff {J : Set B} {w₀J w w' : W} :
    HeClosureLE cs J w₀J w w' ↔
      ∃ h ∈ cs.parabolic J, cs.BruhatLE (heAction w₀J h w) w' := Iff.rfl

/-- The strong Bruhat order refines He's closure relation whenever `w₀J * w₀J = 1`. -/
theorem HeClosureLE.of_bruhatLE {cs : CoxeterSystem M W} {J : Set B} {w₀J w w' : W}
    (hw₀ : w₀J * w₀J = 1) (h : cs.BruhatLE w w') : HeClosureLE cs J w₀J w w' :=
  ⟨1, one_mem _, by rwa [heAction_one hw₀]⟩

/-- Reflexivity of `PaperLib.CoxeterSystem.HeClosureLE` when `w₀J * w₀J = 1`. -/
theorem heClosureLE_refl {J : Set B} {w₀J : W} (hw₀ : w₀J * w₀J = 1) (w : W) :
    HeClosureLE cs J w₀J w w :=
  HeClosureLE.of_bruhatLE hw₀ (cs.bruhatLE_refl w)

/-- **Inversion invariance of He's closure order** for an involution `w₀J ∈ cs.parabolic J`. -/
theorem heClosureLE_iff_inv {J : Set B} {w₀J w w' : W}
    (hmem : w₀J ∈ cs.parabolic J) (hw₀ : w₀J * w₀J = 1) :
    HeClosureLE cs J w₀J w w' ↔ HeClosureLE cs J w₀J w⁻¹ w'⁻¹ := by
  have hdir : ∀ x y : W, HeClosureLE cs J w₀J x y → HeClosureLE cs J w₀J x⁻¹ y⁻¹ :=
    fun x y ⟨h, hh, hle⟩ ↦ ⟨w₀J * h * w₀J, mul_mem (mul_mem hmem hh) hmem,
      by rw [← heAction_inv_eq hw₀]; exact hle.inv⟩
  exact ⟨hdir w w', fun h ↦ by simpa only [inv_inv] using hdir w⁻¹ w'⁻¹ h⟩

/-- **Right-reflection Bruhat step criterion.** If `u⁻¹ * w = t` is a reflection and
`ℓ u < ℓ w`, then `u ≤ w` in the strong Bruhat order. -/
theorem bruhatLE_of_inv_mul_eq_reflection_of_length_lt {u w t : W}
    (ht : cs.IsReflection t) (heq : u⁻¹ * w = t) (hlt : cs.length u < cs.length w) :
    cs.BruhatLE u w :=
  (cs.bruhatStep_iff.mpr ⟨u * t * u⁻¹, ht.conj u,
    by rw [← heq, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one], hlt⟩).bruhatLE

end HeClosure

end PaperLib.CoxeterSystem

/-! ### 2. Symmetric group Bruhat tableau criterion (`namespace PaperLib.Equiv.Perm`) -/

namespace PaperLib.Equiv.Perm

/-- Every transposition `Equiv.swap a b` (`a ≠ b`) is a reflection in `TauCeti.permCoxeterSystem q`.
-/
theorem isReflection_permCoxeterSystem_swap {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    (TauCeti.permCoxeterSystem q).IsReflection (Equiv.swap a b) := by
  suffices hlt : ∀ d : ℕ, ∀ x y : Fin q, x < y → y.val - x.val = d →
      (TauCeti.permCoxeterSystem q).IsReflection (Equiv.swap x y) by
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt (b.val - a.val) a b h rfl
    · rw [Equiv.swap_comm]; exact hlt (a.val - b.val) b a h rfl
  intro d; induction d with
  | zero => intro x y hxy hd; exact absurd hd (by have : x.val < y.val := hxy; omega)
  | succ d ih =>
    intro x y hxy hd
    rcases d with _ | d
    · let k : Fin (q - 1) := ⟨x.val, by omega⟩
      have hswap : Equiv.swap x y = (TauCeti.permCoxeterSystem q).simple k := by
        rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
        exact congrArg₂ Equiv.swap (Fin.ext (by simp [k])) (Fin.ext (by simp [k]; omega))
      exact hswap ▸ (TauCeti.permCoxeterSystem q).isReflection_simple k
    · let c : Fin q := ⟨y.val - 1, by omega⟩; let k : Fin (q - 1) := ⟨y.val - 1, by omega⟩
      have hxc : x < c := Fin.lt_def.mpr (by simp [c]; omega)
      have hs : (TauCeti.permCoxeterSystem q).simple k = Equiv.swap c y := by
        rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
        exact congrArg₂ Equiv.swap (Fin.ext (by simp [c, k])) (Fin.ext (by simp [k]; omega))
      have hconj : (TauCeti.permCoxeterSystem q).simple k * Equiv.swap x c *
          ((TauCeti.permCoxeterSystem q).simple k)⁻¹ = Equiv.swap x y := by
        rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, hs,
          Equiv.swap_apply_of_ne_of_ne hxc.ne hxy.ne, Equiv.swap_apply_left]
      exact hconj ▸ (ih x c hxc (by simp [c]; omega)).conj ((TauCeti.permCoxeterSystem q).simple k)

/-- **Characterization of reflections in `S_q`**: reflections are transpositions `a < b`. -/
theorem isReflection_permCoxeterSystem_iff {q : ℕ} {t : Equiv.Perm (Fin q)} :
    (TauCeti.permCoxeterSystem q).IsReflection t ↔ ∃ a b : Fin q, a < b ∧ t = Equiv.swap a b := by
  refine ⟨fun ⟨w, k, h⟩ ↦ ?_, fun ⟨a, b, hab, h⟩ ↦ h ▸ isReflection_permCoxeterSystem_swap hab.ne⟩
  rw [h, TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap,
    Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
  rcases lt_or_gt_of_ne (w.injective.ne (TauCeti.BraidGroup.strand_ne_strandSucc k)) with h | h
  · exact ⟨_, _, h, rfl⟩
  · exact ⟨_, _, h, Equiv.swap_comm _ _⟩

/-- The **longest element** `w₀ ∈ Equiv.Perm (Fin q)` of the symmetric group (`Fin.revPerm`). -/
@[expose]
def permLongest (q : ℕ) : Equiv.Perm (Fin q) := Fin.revPerm

/-- Evaluation of `PaperLib.Equiv.Perm.permLongest q` sends `i` to `i.rev`. -/
@[simp, grind =]
theorem permLongest_apply (q : ℕ) (i : Fin q) : permLongest q i = i.rev := rfl

/-- The longest permutation `permLongest q` is an involution. -/
@[simp]
theorem permLongest_mul_self (q : ℕ) : permLongest q * permLongest q = 1 := by ext i; simp

/-- The longest permutation `permLongest q` is its own inverse. -/
@[simp]
theorem permLongest_inv (q : ℕ) : (permLongest q)⁻¹ = permLongest q :=
  (eq_inv_of_mul_eq_one_left (permLongest_mul_self q)).symm

/-- **`permLongest q` is the longest element of `TauCeti.permCoxeterSystem q`.** -/
theorem isLongest_permLongest (q : ℕ) :
    (TauCeti.permCoxeterSystem q).IsLongest (permLongest q) := by
  rw [_root_.CoxeterSystem.isLongest_iff]; intro u
  simp only [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  set P := Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2
  have hmul : (Finset.univ.filter fun p : Fin q × Fin q ↦
      p.1 < p.2 ∧ (u * permLongest q) p.2 < (u * permLongest q) p.1).card =
      (P.filter fun p : Fin q × Fin q ↦ u p.1 < u p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev))
      (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2.1⟩,
        by simpa [_root_.Equiv.Perm.mul_apply] using (Finset.mem_filter.mp hp).2.2⟩)
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.2 h.1)
      (fun ⟨x, y⟩ hp ↦ ⟨(y.rev, x.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.rev_lt_rev.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
        by simpa [_root_.Equiv.Perm.mul_apply] using (Finset.mem_filter.mp hp).2⟩, by simp⟩)
  have hu : (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2 ∧ u p.2 < u p.1) =
      P.filter fun p : Fin q × Fin q ↦ ¬ u p.1 < u p.2 := by
    ext ⟨x, y⟩; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h, not_lt.mpr hlt.le⟩,
      fun ⟨h, hn⟩ ↦ ⟨h, lt_of_le_of_ne (not_lt.mp hn) (u.injective.ne h.ne')⟩⟩
  rw [show (Finset.univ.filter fun p : Fin q × Fin q ↦
      p.1 < p.2 ∧ permLongest q p.2 < permLongest q p.1) = P by ext ⟨x, y⟩; simp [P], hmul, hu]
  exact Finset.card_filter_add_card_filter_not (s := P) (fun p ↦ u p.1 < u p.2)

/-- The **Bruhat rank function** `r_w(i, j) = |{k < i | j ≤ w(k)}|` of `w : Equiv.Perm (Fin q)`. -/
@[expose]
def bruhatRank {q : ℕ} (w : Equiv.Perm (Fin q)) (i j : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin q ↦ k.val < i ∧ j ≤ (w k).val).card

/-- Definitional unfolding of `PaperLib.Equiv.Perm.bruhatRank`. -/
theorem bruhatRank_def {q : ℕ} (w : Equiv.Perm (Fin q)) (i j : ℕ) :
    bruhatRank w i j = (Finset.univ.filter fun k : Fin q ↦ k.val < i ∧ j ≤ (w k).val).card := rfl

/-- At row `i = 0`, `bruhatRank` vanishes. -/
@[simp, grind =]
theorem bruhatRank_zero_left {q : ℕ} (w : Equiv.Perm (Fin q)) (j : ℕ) :
    bruhatRank w 0 j = 0 := by
  rw [bruhatRank_def]; simp

/-- Stepping `bruhatRank` from row `i` to `i + 1` (`i < q`). -/
theorem bruhatRank_succ_left {q : ℕ} (w : Equiv.Perm (Fin q)) {i : ℕ} (hi : i < q) (j : ℕ) :
    bruhatRank w (i + 1) j = bruhatRank w i j + if j ≤ (w ⟨i, hi⟩).val then 1 else 0 := by
  rw [bruhatRank_def, bruhatRank_def]
  set S := Finset.univ.filter fun k : Fin q ↦ k.val < i ∧ j ≤ (w k).val
  by_cases hj : j ≤ (w ⟨i, hi⟩).val
  · rw [show (Finset.univ.filter fun k : Fin q ↦ k.val < i + 1 ∧ j ≤ (w k).val) =
      insert ⟨i, hi⟩ S by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      exact ⟨fun ⟨hk, h⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hk)).imp id (⟨·, h⟩),
        fun h ↦ h.elim (fun e ↦ ⟨by omega, (Fin.ext e : k = ⟨i, hi⟩) ▸ hj⟩)
          fun ⟨hk, h⟩ ↦ ⟨Nat.lt_succ_of_lt hk, h⟩⟩,
      Finset.card_insert_of_notMem (by simp [S]), ite_eq_left hj]
  · rw [show (Finset.univ.filter fun k : Fin q ↦ k.val < i + 1 ∧ j ≤ (w k).val) = S by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hk, h⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun e ↦
        hj ((Fin.ext e : k = ⟨i, hi⟩) ▸ h), h⟩, fun ⟨hk, h⟩ ↦ ⟨Nat.lt_succ_of_lt hk, h⟩⟩,
      ite_eq_right hj, add_zero]

private theorem length_lt_length_mul_swap_of_lt {q : ℕ} {u : Equiv.Perm (Fin q)} {a b : Fin q}
    (hab : a < b) (hu : u a < u b) :
    (TauCeti.permCoxeterSystem q).length u <
      (TauCeti.permCoxeterSystem q).length (u * Equiv.swap a b) := by
  simp only [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  set t : Equiv.Perm (Fin q) := Equiv.swap a b
  set Iu := Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2 ∧ u p.2 < u p.1
  set Iw := Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2 ∧ (u * t) p.2 < (u * t) p.1
  let f : Fin q × Fin q → Fin q × Fin q := fun p ↦
    if p.1 < a then (p.1, t p.2) else if b < p.2 then (t p.1, p.2) else p
  have hts : ∀ z : Fin q, t z = a ∨ t z = b ∨ t z = z := fun z ↦ by
    by_cases h1 : z = a
    · exact Or.inr (Or.inl (h1 ▸ Equiv.swap_apply_left a b))
    · by_cases h2 : z = b
      · exact Or.inl (h2 ▸ Equiv.swap_apply_right a b)
      · exact Or.inr (Or.inr (Equiv.swap_apply_of_ne_of_ne h1 h2))
  have hf_inv : ∀ p, f (f p) = p := fun ⟨x, y⟩ ↦ by
    dsimp only [f]; by_cases h1 : x < a
    · simp only [h1, ite_true]; exact Prod.ext rfl (Equiv.swap_apply_self a b y)
    · by_cases h2 : b < y
      · have htx : ¬ t x < a := by
          rcases hts x with h | h | h <;> rw [h]; exacts [lt_irrefl a, hab.not_gt, h1]
        simp only [h1, h2, htx, ite_false, ite_true]
        exact Prod.ext (Equiv.swap_apply_self a b x) rfl
      · simp only [h1, h2, ite_false]
  have hf_mem : ∀ p ∈ Iu, f p ∈ Iw ∧ f p ≠ (a, b) := fun ⟨x, y⟩ hp ↦ by
    rcases (Finset.mem_filter.mp hp).2 with ⟨hxy, huxy⟩; dsimp only [f]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        fun e ↦ h1.ne (congrArg Prod.fst e)⟩
      · rcases hts y with h | h | h <;> rw [h]; exacts [h1, h1.trans hab, hxy]
      · rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, Equiv.swap_apply_self,
          Equiv.swap_apply_of_ne_of_ne h1.ne (h1.trans hab).ne]; exact huxy
    · rw [ite_eq_right h1]; by_cases h2 : b < y
      · rw [ite_eq_left h2]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          fun e ↦ h2.ne' (congrArg Prod.snd e)⟩
        · rcases hts x with h | h | h <;> rw [h]; exacts [hab.trans h2, h2, hxy]
        · rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, Equiv.swap_apply_self,
            Equiv.swap_apply_of_ne_of_ne (hab.trans h2).ne' h2.ne']; exact huxy
      · rw [ite_eq_right h2]
        have hx : u x ≤ u (t x) := by
          by_cases hxa : x = a
          · rw [hxa]; simpa [t] using hu.le
          · simp [t, Equiv.swap_apply_of_ne_of_ne hxa (hxy.trans_le (not_lt.mp h2)).ne]
        have hy : u (t y) ≤ u y := by
          by_cases hyb : y = b
          · rw [hyb]; simpa [t] using hu.le
          · simp [t, Equiv.swap_apply_of_ne_of_ne ((not_lt.mp h1).trans_lt hxy).ne' hyb]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy,
            by simpa [_root_.Equiv.Perm.mul_apply] using (hy.trans_lt huxy).trans_le hx⟩,
          fun e ↦ by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact lt_asymm hu huxy⟩
  have hsub : Iu.image f ⊂ Iw := (Finset.ssubset_iff_of_subset
    (fun _ hp ↦ by rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩; exact (hf_mem r hr).1)).mpr
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab,
        by simpa [Iw, t, _root_.Equiv.Perm.mul_apply] using hu⟩,
      fun hm ↦ by rcases Finset.mem_image.mp hm with ⟨r, hr, e⟩; exact (hf_mem r hr).2 e⟩
  exact (Finset.card_image_of_injective Iu (Function.LeftInverse.injective hf_inv)).symm.trans_lt
    (Finset.card_lt_card hsub)

/-- Right-multiplying `u` by `(a b)` (`a < b`) increases Coxeter length iff `u a < u b`. -/
theorem length_lt_length_mul_swap_iff {q : ℕ} {u : Equiv.Perm (Fin q)} {a b : Fin q}
    (hab : a < b) :
    (TauCeti.permCoxeterSystem q).length u <
      (TauCeti.permCoxeterSystem q).length (u * Equiv.swap a b) ↔ u a < u b := by
  refine ⟨fun hlt ↦ (lt_or_gt_of_ne (u.injective.ne hab.ne)).resolve_right fun h ↦ ?_,
    length_lt_length_mul_swap_of_lt hab⟩
  have hback := length_lt_length_mul_swap_of_lt (u := u * Equiv.swap a b) hab
    (by simpa [_root_.Equiv.Perm.mul_apply] using h)
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at hback; exact lt_asymm hlt hback

private theorem bruhatRank_mul_swap {q : ℕ} {u : Equiv.Perm (Fin q)} {a b : Fin q}
    (hab : a < b) (hu : u a < u b) (i j : ℕ) :
    bruhatRank (u * Equiv.swap a b) i j = bruhatRank u i j +
      if a.val < i ∧ i ≤ b.val ∧ (u a).val < j ∧ j ≤ (u b).val then 1 else 0 := by
  set t : Equiv.Perm (Fin q) := Equiv.swap a b
  set Su := Finset.univ.filter fun k : Fin q ↦ k.val < i ∧ j ≤ (u k).val
  set Sw := Finset.univ.filter fun k : Fin q ↦ k.val < i ∧ j ≤ ((u * t) k).val
  change Sw.card = Su.card + _
  by_cases hbi : b.val < i
  · rw [ite_eq_right (by omega), add_zero]
    have htk : ∀ k : Fin q, k.val < i → (t k).val < i := fun k hk ↦ by
      by_cases hka : k = a
      · simpa [t, hka] using hbi
      · by_cases hkb : k = b
        · simpa [t, hkb] using (show a.val < b.val from hab).trans hbi
        · rwa [Equiv.swap_apply_of_ne_of_ne hka hkb]
    refine Finset.card_bij (fun k _ ↦ t k)
      (fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2; rw [_root_.Equiv.Perm.mul_apply] at hk'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk k hk'.1, hk'.2⟩)
      (fun _ _ _ _ h ↦ t.injective h)
      (fun k hk ↦ ⟨t k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        htk k (Finset.mem_filter.mp hk).2.1, by
          rw [_root_.Equiv.Perm.mul_apply, Equiv.swap_apply_self]
          exact (Finset.mem_filter.mp hk).2.2⟩,
        Equiv.swap_apply_self _ _ _⟩)
  · have hne_a : ∀ k : Fin q, k ≠ a → (k ∈ Sw ↔ k ∈ Su) := fun k hka ↦ by
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and,
        _root_.Equiv.Perm.mul_apply]
      by_cases hkb : k = b
      · simp [hkb, hbi]
      · simp [t, Equiv.swap_apply_of_ne_of_ne hka hkb]
    by_cases hrect : a.val < i ∧ i ≤ b.val ∧ (u a).val < j ∧ j ≤ (u b).val
    · rw [ite_eq_left hrect, show Sw = insert a Su by
        ext k; by_cases hka : k = a
        · rw [hka, Finset.mem_filter]
          simp [t, _root_.Equiv.Perm.mul_apply, hrect.1, hrect.2.2.2]
        · simp [hne_a k hka, hka],
        Finset.card_insert_of_notMem (by
          simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
    · rw [ite_eq_right hrect, add_zero, show Sw = Su by
        ext k; by_cases hka : k = a
        · rw [hka, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, _root_.Equiv.Perm.mul_apply, t,
            Equiv.swap_apply_left]
          have : (u a).val < (u b).val := hu
          exact ⟨fun h ↦ ⟨h.1, by_contra fun hn ↦ hrect ⟨h.1, le_of_not_gt hbi, by omega, h.2⟩⟩,
            fun h ↦ ⟨h.1, by omega⟩⟩
        · exact hne_a k hka]

/-- **Necessity of the Bruhat tableau criterion (Björner–Brenti).** If `u ≤ v` in
`TauCeti.permCoxeterSystem q`, then `bruhatRank u i j ≤ bruhatRank v i j` for all `i, j`. -/
theorem bruhatLE_implies_bruhatRank_le {q : ℕ} {u v : Equiv.Perm (Fin q)}
    (h : (TauCeti.permCoxeterSystem q).BruhatLE u v) :
    ∀ i j : ℕ, bruhatRank u i j ≤ bruhatRank v i j := by
  rw [_root_.CoxeterSystem.bruhatLE_iff_reflTransGen] at h; induction h with
  | refl => exact fun _ _ ↦ le_rfl
  | @tail w z _ hstep ih =>
    intro i j
    obtain ⟨t, ht, rfl, hlt⟩ := (TauCeti.permCoxeterSystem q).bruhatStep_iff.mp hstep
    obtain ⟨a, b, hab, heq⟩ := isReflection_permCoxeterSystem_iff.mp
      (by simpa [mul_assoc] using ht.conj w⁻¹)
    have htw : t * w = w * Equiv.swap a b := by rw [← heq]; simp
    rw [htw] at hlt ⊢; rw [bruhatRank_mul_swap hab ((length_lt_length_mul_swap_iff hab).mp hlt)]
    exact (ih i j).trans (Nat.le_add_right _ _)

private theorem bruhatRank_split_at {q : ℕ} (σ : Equiv.Perm (Fin q)) {a : Fin q} {i : ℕ}
    (hai : a.val < i) (t : ℕ) :
    bruhatRank σ i t = bruhatRank σ a.val t + (if t ≤ (σ a).val then 1 else 0) +
      (Finset.univ.filter fun k : Fin q ↦ a < k ∧ k.val < i ∧ t ≤ (σ k).val).card := by
  set S := Finset.univ.filter fun k : Fin q ↦ k.val < i ∧ t ≤ (σ k).val
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun k : Fin q ↦ k.val < a.val + 1)
  rw [bruhatRank_def, ← h1, show (S.filter fun k : Fin q ↦ k.val < a.val + 1).card =
      bruhatRank σ (a.val + 1) t by
    rw [bruhatRank_def]; congr 1; ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega, show (S.filter fun k : Fin q ↦ ¬ k.val < a.val + 1).card =
      (Finset.univ.filter fun k : Fin q ↦ a < k ∧ k.val < i ∧ t ≤ (σ k).val).card by
    congr 1; ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega,
    bruhatRank_succ_left σ a.isLt t]

/-- **Bruhat tableau criterion (Björner–Brenti).** Two permutations `u, v : Equiv.Perm (Fin q)`
satisfy `u ≤ v` in `TauCeti.permCoxeterSystem q` iff
`bruhatRank u i j ≤ bruhatRank v i j` for all `i, j : ℕ`. -/
theorem bruhatLE_iff_bruhatRank_le {q : ℕ} {u v : Equiv.Perm (Fin q)} :
    (TauCeti.permCoxeterSystem q).BruhatLE u v ↔
      ∀ i j : ℕ, bruhatRank u i j ≤ bruhatRank v i j := by
  refine ⟨bruhatLE_implies_bruhatRank_le, fun hrank ↦ ?_⟩
  have hbound : ∀ w : Equiv.Perm (Fin q), (TauCeti.permCoxeterSystem q).length w ≤ q * q :=
    fun w ↦ by rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
               exact (Finset.card_filter_le _ _).trans (by simp)
  suffices H : ∀ d : ℕ, ∀ w : Equiv.Perm (Fin q),
      q * q + 1 - (TauCeti.permCoxeterSystem q).length w ≤ d →
      (∀ i j : ℕ, bruhatRank w i j ≤ bruhatRank v i j) →
      (TauCeti.permCoxeterSystem q).BruhatLE w v from
    H (q * q + 1 - (TauCeti.permCoxeterSystem q).length u) u le_rfl hrank
  intro d; induction d with
  | zero => intro w hd _; have := hbound w; omega
  | succ d ih =>
    intro w hd hw
    by_cases hwv : w = v
    · exact hwv ▸ (TauCeti.permCoxeterSystem q).bruhatLE_refl v
    have hne : (Finset.univ.filter fun k : Fin q ↦ w k ≠ v k).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact hwv (Equiv.ext fun k ↦ by_contra fun hk ↦ h (Finset.mem_univ k) hk)
    let a : Fin q := (Finset.univ.filter fun k : Fin q ↦ w k ≠ v k).min' hne
    have ha_ne : w a ≠ v a := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have ha_min : ∀ k : Fin q, k < a → w k = v k := fun k hk ↦ by_contra fun hk_ne ↦
      (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩)).not_gt hk
    have hpref : ∀ t : ℕ, bruhatRank w a.val t = bruhatRank v a.val t := fun t ↦ by
      rw [bruhatRank_def, bruhatRank_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hk, h⟩ ↦ ⟨hk, by rwa [← ha_min k hk]⟩, fun ⟨hk, h⟩ ↦ ⟨hk, by rwa [ha_min k hk]⟩⟩
    have hwa_lt : w a < v a := by
      have hstep := hw (a.val + 1) (w a).val
      rw [bruhatRank_succ_left w a.isLt, bruhatRank_succ_left v a.isLt, hpref,
        ite_eq_left le_rfl] at hstep
      exact Fin.lt_def.mpr (lt_of_le_of_ne
        (by_contra fun hgt ↦ by rw [ite_eq_right hgt] at hstep; omega) (Fin.val_ne_of_ne ha_ne))
    let B := Finset.univ.filter fun k : Fin q ↦ a < k ∧ w a < w k ∧ w k ≤ v a
    have hBne : B.Nonempty := by
      have hwva : w (w⁻¹ (v a)) = v a := Equiv.apply_symm_apply w (v a)
      refine ⟨w⁻¹ (v a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rwa [hwva], by rw [hwva]⟩⟩
      by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
      · rw [heq] at hwva; exact ha_ne hwva
      · exact hlt.ne (v.injective ((ha_min _ hlt).symm.trans hwva))
    let b : Fin q := B.min' hBne
    obtain ⟨hab, hwab, hwbv⟩ := (Finset.mem_filter.mp (Finset.min'_mem B hBne)).2
    have hb_min : ∀ k : Fin q, a < k → k < b → w k < w a ∨ v a < w k := fun k hak hkb ↦
      (lt_or_gt_of_ne (w.injective.ne hak.ne')).imp id fun h ↦ lt_of_not_ge fun hle ↦
        (Finset.min'_le B k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak, h, hle⟩)).not_gt hkb
    set w' := w * Equiv.swap a b
    have hlen_lt : (TauCeti.permCoxeterSystem q).length w <
        (TauCeti.permCoxeterSystem q).length w' := length_lt_length_mul_swap_of_lt hab hwab
    refine (CoxeterSystem.bruhatLE_of_inv_mul_eq_reflection_of_length_lt
      (TauCeti.permCoxeterSystem q)
      (isReflection_permCoxeterSystem_swap hab.ne) (inv_mul_cancel_left w _) hlen_lt).trans
      (ih w' (by have := hbound w'; omega) fun i j ↦ ?_)
    rw [bruhatRank_mul_swap hab hwab]; split_ifs with hrect
    · rcases hrect with ⟨hai, hib, hwaj, hjwb⟩; set j₁ : ℕ := (v a).val + 1
      have hw_j := bruhatRank_split_at w hai j; have hw_j1 := bruhatRank_split_at w hai j₁
      have hv_j := bruhatRank_split_at v hai j; have hv_j1 := bruhatRank_split_at v hai j₁
      have htail_w :
          (Finset.univ.filter fun k : Fin q ↦ a < k ∧ k.val < i ∧ j ≤ (w k).val) =
          (Finset.univ.filter fun k : Fin q ↦ a < k ∧ k.val < i ∧ j₁ ≤ (w k).val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hak, hki, _⟩ ↦ ⟨hak, hki, ?_⟩, fun ⟨hak, hki, _⟩ ↦ ⟨hak, hki, by omega⟩⟩
        rcases hb_min k hak (Fin.lt_def.mpr (lt_of_lt_of_le hki hib)) with h | h <;>
          (simp only [Fin.lt_def] at h; omega)
      have htail_v :
          (Finset.univ.filter fun k : Fin q ↦ a < k ∧ k.val < i ∧ j₁ ≤ (v k).val).card ≤
          (Finset.univ.filter fun k : Fin q ↦ a < k ∧ k.val < i ∧ j ≤ (v k).val).card :=
        Finset.card_le_card fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hk.1, hk.2.1, by omega⟩
      have : (w a).val < (v a).val := hwa_lt; have := hpref j; have := hpref j₁; have := hw i j₁
      rw [htail_w] at hw_j; split_ifs at hw_j hw_j1 hv_j hv_j1 <;> omega
    · rw [add_zero]; exact hw i j

end PaperLib.Equiv.Perm

/-! ### 3. Unitary Grassmannian Weyl representatives `W(a, b)` (`namespace PaperLib.EkedahlOort`) -/

namespace PaperLib.EkedahlOort

/-- The **unitary maximal parabolic index set** `J_{q, b} = {i ∈ Fin (q - 1) | i + 1 ≠ b}`. -/
@[expose]
def unitaryParabolicSet (q b : ℕ) : Set (Fin (q - 1)) := {i | i.val + 1 ≠ b}

/-- Membership characterization of `PaperLib.EkedahlOort.unitaryParabolicSet`. -/
@[simp, grind =]
theorem mem_unitaryParabolicSet_iff {q b : ℕ} {i : Fin (q - 1)} :
    i ∈ unitaryParabolicSet q b ↔ i.val + 1 ≠ b := Iff.rfl

/-- A permutation `w : Equiv.Perm (Fin q)` is a **unitary Grassmannian Weyl representative**
when it belongs to `{}^{J_{q,b}} S_q`. -/
@[expose]
def IsUnitaryWeylRep (q b : ℕ) (w : Equiv.Perm (Fin q)) : Prop :=
  CoxeterSystem.IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem q) (unitaryParabolicSet q b) w

/-- Propositional unfolding of `PaperLib.EkedahlOort.IsUnitaryWeylRep`. -/
theorem isUnitaryWeylRep_def (q b : ℕ) (w : Equiv.Perm (Fin q)) :
    IsUnitaryWeylRep q b w =
      CoxeterSystem.IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem q)
        (unitaryParabolicSet q b) w := rfl

/-- **Two-block monotonicity characterization of `IsUnitaryWeylRep`**: `w ∈ {}^{J_{q,b}} S_q` iff
`w⁻¹` is strictly increasing on `{0, …, b - 1}` and on `{b, …, q - 1}`. -/
theorem isUnitaryWeylRep_iff {q b : ℕ} {w : Equiv.Perm (Fin q)} :
    IsUnitaryWeylRep q b w ↔
      (∀ i j : Fin q, i < j → j.val < b → w⁻¹ i < w⁻¹ j) ∧
        (∀ i j : Fin q, i < j → b ≤ i.val → w⁻¹ i < w⁻¹ j) := by
  rw [isUnitaryWeylRep_def, CoxeterSystem.isLeftMinimalCosetRep_iff]
  constructor
  · intro hw
    have hadj : ∀ m : ℕ, (hm : m + 1 < q) → m + 1 ≠ b →
        w⁻¹ ⟨m, by omega⟩ < w⁻¹ ⟨m + 1, hm⟩ := fun m hm hmb ↦ by
      let k : Fin (q - 1) := ⟨m, by omega⟩
      have hnd := hw k hmb; rw [TauCeti.isLeftDescent_permCoxeterSystem_iff] at hnd
      have hlt := lt_of_le_of_ne (not_lt.mp hnd)
        (w⁻¹.injective.ne (TauCeti.BraidGroup.strand_ne_strandSucc k))
      rwa [show TauCeti.BraidGroup.strand k = ⟨m, by omega⟩ from Fin.ext (by simp [k]),
        show TauCeti.BraidGroup.strandSucc k = ⟨m + 1, hm⟩ from Fin.ext (by simp [k])] at hlt
    have hchain : ∀ n : ℕ, ∀ i j : Fin q, i.val + n + 1 = j.val →
        (∀ m : ℕ, i.val ≤ m → m < j.val → m + 1 ≠ b) → w⁻¹ i < w⁻¹ j := by
      intro n; induction n with
      | zero =>
        intro i j hij hne
        exact (Fin.ext (by omega) : (⟨i.val + 1, by omega⟩ : Fin q) = j) ▸
          hadj i.val (by omega) (hne i.val le_rfl (by omega))
      | succ n ih =>
        intro i j hij hne
        exact (ih i ⟨i.val + n + 1, by omega⟩ rfl fun r h1 h2 ↦ hne r h1 (by dsimp at h2; omega))
          |>.trans ((Fin.ext (by omega) : (⟨i.val + n + 1 + 1, by omega⟩ : Fin q) = j) ▸
            hadj (i.val + n + 1) (by omega) (hne _ (by omega) (by omega)))
    exact ⟨fun i j hij _ ↦ hchain (j.val - i.val - 1) i j (by have : i.val < j.val := hij; omega)
        (fun _ _ _ ↦ by omega),
      fun i j hij _ ↦ hchain (j.val - i.val - 1) i j (by have : i.val < j.val := hij; omega)
        (fun _ _ _ ↦ by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    rw [TauCeti.isLeftDescent_permCoxeterSystem_iff]
    rcases lt_or_gt_of_ne (show k.val + 1 ≠ b from hk) with h | h
    · exact lt_asymm (h1 _ _ (Fin.lt_def.mpr (by simp)) (by simpa using h))
    · exact lt_asymm (h2 _ _ (Fin.lt_def.mpr (by simp)) (by simp; omega))

/-- The **parabolic longest element** `w₀,J ∈ Equiv.Perm (Fin q)` of `S_b × S_{q - b}`, reversing
`{0, …, b - 1}` and `{b, …, q - 1}` independently when `b ≤ q`. -/
@[expose]
def unitaryParabolicLongest (q b : ℕ) : Equiv.Perm (Fin q) :=
  let f : Fin q → Fin q := fun i ↦
    if h : i.val < min b q then ⟨min b q - 1 - i.val, by omega⟩
    else ⟨min b q + q - 1 - i.val, by omega⟩
  have hf : Function.Involutive f := fun i ↦ by
    dsimp only [f]; split_ifs with h1 h2 h3
    · exact Fin.ext (by dsimp; omega)
    · exfalso; dsimp at h2; omega
    · exfalso; dsimp at h3; omega
    · exact Fin.ext (by dsimp; omega)
  ⟨f, f, hf, hf⟩

/-- Definitional unfolding of `PaperLib.EkedahlOort.unitaryParabolicLongest` on underlying values.
-/
theorem unitaryParabolicLongest_def (q b : ℕ) (i : Fin q) :
    (unitaryParabolicLongest q b i).val =
      if i.val < min b q then min b q - 1 - i.val else min b q + q - 1 - i.val := by
  dsimp only [unitaryParabolicLongest, Equiv.coe_fn_mk]; split_ifs <;> rfl

/-- The parabolic longest element `unitaryParabolicLongest q b` is an involution. -/
@[simp]
theorem unitaryParabolicLongest_mul_self (q b : ℕ) :
    unitaryParabolicLongest q b * unitaryParabolicLongest q b = 1 := by
  ext i; rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.one_apply]
  have h1 := unitaryParabolicLongest_def q b i
  have h2 := unitaryParabolicLongest_def q b (unitaryParabolicLongest q b i)
  split_ifs at h1 h2 <;> omega

private theorem mem_parabolic_unitaryParabolicSet_iff {q b : ℕ} {w : Equiv.Perm (Fin q)} :
    w ∈ (TauCeti.permCoxeterSystem q).parabolic (unitaryParabolicSet q b) ↔
      ∀ i : Fin q, (w i).val < b ↔ i.val < b := by
  constructor
  · intro hw
    let H : Subgroup (Equiv.Perm (Fin q)) :=
      { carrier := {σ | ∀ i : Fin q, (σ i).val < b ↔ i.val < b}
        mul_mem' := fun ha hb' i ↦ (ha _).trans (hb' i)
        one_mem' := fun _ ↦ Iff.rfl
        inv_mem' := fun {σ} hσ i ↦ by simpa [_root_.Equiv.Perm.inv_def] using (hσ (σ⁻¹ i)).symm }
    exact (((TauCeti.permCoxeterSystem q).parabolic_le_iff.mpr fun k hk i ↦ by
      rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
      have : k.val + 1 ≠ b := hk; split_ifs <;> omega) : _ ≤ H) hw
  · intro hw; induction hn : (TauCeti.permCoxeterSystem q).length w generalizing w with
    | zero => rw [(TauCeti.permCoxeterSystem q).length_eq_zero_iff] at hn; exact hn ▸ one_mem _
    | succ k ih =>
      obtain ⟨i, hi⟩ := (TauCeti.permCoxeterSystem q).exists_rightDescent_of_ne_one (w := w)
        fun h ↦ by rw [h, (TauCeti.permCoxeterSystem q).length_one] at hn; omega
      have hiJ : i ∈ unitaryParabolicSet q b := fun heq ↦ by
        have := (hw (TauCeti.BraidGroup.strand i)).mpr (by simp; omega)
        have := mt (hw (TauCeti.BraidGroup.strandSucc i)).mp (by simp; omega)
        have : (w (TauCeti.BraidGroup.strandSucc i)).val < (w (TauCeti.BraidGroup.strand i)).val :=
          TauCeti.isRightDescent_permCoxeterSystem_iff.mp hi
        omega
      simpa [mul_assoc] using mul_mem
        (ih (w := w * (TauCeti.permCoxeterSystem q).simple i) (fun x ↦ by
          rw [_root_.Equiv.Perm.mul_apply, hw, TauCeti.permCoxeterSystem_simple,
            TauCeti.BraidGroup.val_transposition_apply]
          have : i.val + 1 ≠ b := hiJ; split_ifs <;> omega)
        (by have := (TauCeti.permCoxeterSystem q).isRightDescent_iff.mp hi; omega))
        ((TauCeti.permCoxeterSystem q).simple_mem_parabolic hiJ)

/-- `unitaryParabolicLongest q b` lies in `parabolic (unitaryParabolicSet q b)`. -/
theorem unitaryParabolicLongest_mem_parabolic (q b : ℕ) :
    unitaryParabolicLongest q b ∈
      (TauCeti.permCoxeterSystem q).parabolic (unitaryParabolicSet q b) :=
  mem_parabolic_unitaryParabolicSet_iff.mpr fun i ↦ by
    rw [unitaryParabolicLongest_def]; split_ifs <;> omega

/-- **Conjugation of simple reflections by `unitaryParabolicLongest q b`** (`b ≤ q`). -/
theorem unitaryParabolicLongest_mul_simple_mul {q b : ℕ} (hb : b ≤ q) {k : Fin (q - 1)}
    (hk : k ∈ unitaryParabolicSet q b) :
    unitaryParabolicLongest q b * (TauCeti.permCoxeterSystem q).simple k *
      unitaryParabolicLongest q b =
      (TauCeti.permCoxeterSystem q).simple
        (if h : k.val + 1 < b then ⟨b - 2 - k.val, by omega⟩
          else ⟨b + q - 2 - k.val, by
            have := mem_unitaryParabolicSet_iff.mp hk; have := k.isLt; omega⟩) := by
  have hkb : k.val + 1 ≠ b := hk; have hki := k.isLt
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple,
    TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap,
    Equiv.mul_swap_eq_swap_mul, mul_assoc, unitaryParabolicLongest_mul_self, mul_one]
  split_ifs with hlt <;> rw [Equiv.swap_comm] <;> (congr 1 <;> apply Fin.ext) <;>
    (rw [unitaryParabolicLongest_def, min_eq_left hb]; simp only [TauCeti.BraidGroup.val_strand,
      TauCeti.BraidGroup.val_strandSucc]; split_ifs <;> omega)

/-- **Unitary signature duality.** Conjugation by `permLongest q` exchanges `IsUnitaryWeylRep q b`
and `IsUnitaryWeylRep q (q - b)` for `b ≤ q`. -/
theorem unitaryWeylRep_conj_permLongest {q b : ℕ} (hb : b ≤ q) (w : Equiv.Perm (Fin q)) :
    IsUnitaryWeylRep q b w ↔
      IsUnitaryWeylRep q (q - b) (Equiv.Perm.permLongest q * w * Equiv.Perm.permLongest q) := by
  have hdir : ∀ {c : ℕ}, c ≤ q → ∀ u : Equiv.Perm (Fin q), IsUnitaryWeylRep q c u →
      IsUnitaryWeylRep q (q - c) (Equiv.Perm.permLongest q * u * Equiv.Perm.permLongest q) := by
    intro c hc u hu; rw [isUnitaryWeylRep_iff] at hu ⊢
    rw [show (Equiv.Perm.permLongest q * u * Equiv.Perm.permLongest q)⁻¹ =
      Equiv.Perm.permLongest q * u⁻¹ * Equiv.Perm.permLongest q by simp [mul_assoc]]
    simp only [show ∀ i : Fin q, (Equiv.Perm.permLongest q * u⁻¹ * Equiv.Perm.permLongest q) i =
      (u⁻¹ i.rev).rev from fun i ↦ by simp [_root_.Equiv.Perm.mul_apply], Fin.rev_lt_rev]
    exact ⟨fun i j hij _ ↦ hu.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij) (by rw [Fin.val_rev]; omega),
      fun i j hij _ ↦ hu.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij) (by rw [Fin.val_rev]; omega)⟩
  refine ⟨hdir hb w, fun h ↦ ?_⟩
  have hback := hdir (Nat.sub_le q b) _ h; rw [Nat.sub_sub_self hb] at hback
  rwa [show Equiv.Perm.permLongest q *
      (Equiv.Perm.permLongest q * w * Equiv.Perm.permLongest q) * Equiv.Perm.permLongest q = w by
    simp only [← mul_assoc, Equiv.Perm.permLongest_mul_self, one_mul]
    rw [mul_assoc, Equiv.Perm.permLongest_mul_self, mul_one]] at hback

/-! ### 4. Symplectic Weyl representatives `W_q ⊂ S_{2q}` (`namespace PaperLib.EkedahlOort`) -/

/-- A permutation `ω : Equiv.Perm (Fin (2 * q))` is a **symplectic Weyl representative**
(`ω ∈ W_q ⊂ S_{2q}`) when `ω⁻¹` is strictly increasing on `{0, …, q - 1}` and
`(ω i).val + (ω i.rev).val = 2 * q - 1` for all `i`. -/
@[expose]
def IsSymplecticWeylRep (q : ℕ) (ω : Equiv.Perm (Fin (2 * q))) : Prop :=
  (∀ i j : Fin (2 * q), i < j → j.val < q → ω⁻¹ i < ω⁻¹ j) ∧
    ∀ i : Fin (2 * q), (ω i).val + (ω (Fin.rev i)).val = 2 * q - 1

/-- Characterization of `PaperLib.EkedahlOort.IsSymplecticWeylRep`. -/
@[grind =]
theorem isSymplecticWeylRep_iff {q : ℕ} {ω : Equiv.Perm (Fin (2 * q))} :
    IsSymplecticWeylRep q ω ↔
      (∀ i j : Fin (2 * q), i < j → j.val < q → ω⁻¹ i < ω⁻¹ j) ∧
        ∀ i : Fin (2 * q), (ω i).val + (ω (Fin.rev i)).val = 2 * q - 1 := Iff.rfl

/-- A symplectic Weyl representative commutes with `Fin.rev`. -/
theorem IsSymplecticWeylRep.apply_rev {q : ℕ} {ω : Equiv.Perm (Fin (2 * q))}
    (hω : IsSymplecticWeylRep q ω) (i : Fin (2 * q)) : ω i.rev = (ω i).rev := by
  apply Fin.ext; have := hω.2 i; rw [Fin.val_rev]; omega

/-- The inverse of a symplectic Weyl representative also commutes with `Fin.rev`. -/
theorem IsSymplecticWeylRep.symm_apply_rev {q : ℕ} {ω : Equiv.Perm (Fin (2 * q))}
    (hω : IsSymplecticWeylRep q ω) (i : Fin (2 * q)) : ω⁻¹ i.rev = (ω⁻¹ i).rev := by
  apply ω.injective; simp only [_root_.Equiv.Perm.inv_def, Equiv.apply_symm_apply, hω.apply_rev]

/-- Every symplectic Weyl representative in `S_{2q}` is a unitary Grassmannian representative of
type `(q, q)`. -/
theorem IsSymplecticWeylRep.isUnitaryWeylRep {q : ℕ} {ω : Equiv.Perm (Fin (2 * q))}
    (hω : IsSymplecticWeylRep q ω) : IsUnitaryWeylRep (2 * q) q ω := by
  rw [isUnitaryWeylRep_iff]; refine ⟨hω.1, fun i j hij _ ↦ ?_⟩
  have hrev := hω.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij) (by rw [Fin.val_rev]; omega)
  rwa [hω.symm_apply_rev, hω.symm_apply_rev, Fin.rev_lt_rev] at hrev

/-- **First-half rigidity of symplectic Weyl representatives**: agreeing on `i < q` forces equality.
-/
theorem symplecticWeylRep_eq_of_first_half {q : ℕ} {ω₁ ω₂ : Equiv.Perm (Fin (2 * q))}
    (h₁ : IsSymplecticWeylRep q ω₁) (h₂ : IsSymplecticWeylRep q ω₂)
    (hfirst : ∀ i : Fin (2 * q), i.val < q → ω₁ i = ω₂ i) : ω₁ = ω₂ := by
  ext i; by_cases hi : i.val < q
  · exact congrArg Fin.val (hfirst i hi)
  · have heq := hfirst i.rev (by rw [Fin.val_rev]; omega)
    rw [h₁.apply_rev, h₂.apply_rev, Fin.rev_inj] at heq; exact congrArg Fin.val heq

/-- The **Oort elementary sequence** `φ_ω(k) = bruhatRank ω k q` of
`ω : Equiv.Perm (Fin (2 * q))`. -/
@[expose]
def elementarySeqOfSymplecticWeylRep {q : ℕ} (ω : Equiv.Perm (Fin (2 * q))) : Fin (q + 1) → ℕ :=
  fun k ↦ Equiv.Perm.bruhatRank ω k.val q

/-- Evaluation of `PaperLib.EkedahlOort.elementarySeqOfSymplecticWeylRep ω` at index `k`. -/
@[simp, grind =]
theorem elementarySeqOfSymplecticWeylRep_apply {q : ℕ} (ω : Equiv.Perm (Fin (2 * q)))
    (k : Fin (q + 1)) :
    elementarySeqOfSymplecticWeylRep ω k = Equiv.Perm.bruhatRank ω k.val q := rfl

/-- Every permutation `ω : Equiv.Perm (Fin (2 * q))` yields an Oort elementary sequence. -/
theorem isElementarySeq_elementarySeqOfSymplecticWeylRep {q : ℕ} (ω : Equiv.Perm (Fin (2 * q))) :
    IsElementarySeq (elementarySeqOfSymplecticWeylRep ω) := by
  rw [isElementarySeq_iff]; refine ⟨by simp, fun i ↦ ?_⟩
  simp only [elementarySeqOfSymplecticWeylRep_apply, Fin.val_castSucc, Fin.val_succ]
  rw [Equiv.Perm.bruhatRank_succ_left ω (by omega)]; split_ifs <;> omega

private theorem sub_finalExtension_lt {q : ℕ} {φ : Fin (q + 1) → ℕ} (hφ : IsElementarySeq φ)
    {j : Fin (2 * q)} (h : ¬ finalExtension φ j.castSucc < finalExtension φ j.succ) :
    j.val - finalExtension φ j.castSucc < q := by
  have hle := hφ.finalExtension.apply_le_add_sub (Fin.le_last j.succ)
  have := hφ.finalExtension.castSucc_le_succ j
  rw [hφ.finalExtension_last, Fin.val_last, Fin.val_succ] at hle; omega

/-- The **symplectic Weyl representative** `ω_φ ∈ Equiv.Perm (Fin (2 * q))` reconstructed from an
Oort elementary sequence `φ` of genus `q`. -/
@[expose]
noncomputable def symplecticWeylRepOfElementarySeq {q : ℕ} (φ : Fin (q + 1) → ℕ)
    (hφ : IsElementarySeq φ) : Equiv.Perm (Fin (2 * q)) :=
  let f : Fin (2 * q) → Fin (2 * q) := fun j ↦
    if h : finalExtension φ j.castSucc < finalExtension φ j.succ then
      ⟨q + finalExtension φ j.castSucc, by
        have hmono := hφ.finalExtension.monotone (Fin.le_last j.succ)
        rw [hφ.finalExtension_last] at hmono; omega⟩
    else ⟨j.val - finalExtension φ j.castSucc, by omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp <| by
    have hne : ∀ j₁ j₂ : Fin (2 * q), j₁ < j₂ → f j₁ ≠ f j₂ := fun j₁ j₂ hj12 heq ↦ by
      have hval := congrArg Fin.val heq; have hfe := hφ.finalExtension
      have h12 : j₁.succ ≤ j₂.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hj12
      dsimp only [f] at hval; split_ifs at hval with h1 h2 h2 <;> dsimp only at hval
      · have := hfe.monotone h12; omega
      · have := sub_finalExtension_lt hφ h2; omega
      · have := sub_finalExtension_lt hφ h1; omega
      · have hsub := hfe.apply_le_add_sub h12; have := hfe.castSucc_le_succ j₁
        have ha1 := hfe.apply_le_val j₁.castSucc; have ha2 := hfe.apply_le_val j₂.castSucc
        rw [Fin.val_castSucc, Fin.val_succ] at hsub; rw [Fin.val_castSucc] at ha1 ha2; omega
    intro j₁ j₂ heq; rcases lt_trichotomy j₁ j₂ with h | rfl | h
    · exact absurd heq (hne j₁ j₂ h)
    · rfl
    · exact absurd heq.symm (hne j₂ j₁ h))

/-- Definitional evaluation formula for `PaperLib.EkedahlOort.symplecticWeylRepOfElementarySeq`. -/
theorem val_symplecticWeylRepOfElementarySeq_apply {q : ℕ} (φ : Fin (q + 1) → ℕ)
    (hφ : IsElementarySeq φ) (j : Fin (2 * q)) :
    (symplecticWeylRepOfElementarySeq φ hφ j).val =
      if finalExtension φ j.castSucc < finalExtension φ j.succ then
        q + finalExtension φ j.castSucc
      else j.val - finalExtension φ j.castSucc := by
  rw [symplecticWeylRepOfElementarySeq, Equiv.ofBijective_apply]; split_ifs <;> rfl

/-- `symplecticWeylRepOfElementarySeq φ hφ` satisfies `IsSymplecticWeylRep q`. -/
theorem isSymplecticWeylRep_symplecticWeylRepOfElementarySeq {q : ℕ} (φ : Fin (q + 1) → ℕ)
    (hφ : IsElementarySeq φ) : IsSymplecticWeylRep q (symplecticWeylRepOfElementarySeq φ hφ) := by
  set ω := symplecticWeylRepOfElementarySeq φ hφ
  have hfe := hφ.finalExtension; have hval := val_symplecticWeylRepOfElementarySeq_apply φ hφ
  have hlt_q : ∀ j : Fin (2 * q),
      (ω j).val < q ↔ ¬ finalExtension φ j.castSucc < finalExtension φ j.succ := fun j ↦ by
    rw [hval j]; split_ifs with h
    · omega
    · simpa [h] using sub_finalExtension_lt hφ h
  refine ⟨fun i j hij hjb ↦ ?_, fun j ↦ ?_⟩
  · set a := ω⁻¹ i; set b := ω⁻¹ j
    have ha_eq : ω a = i := Equiv.apply_symm_apply ω i
    have hb_eq : ω b = j := Equiv.apply_symm_apply ω j
    have hb_lt := (hlt_q b).mp (by rw [hb_eq]; exact hjb)
    by_contra hba
    have hsub := hfe.apply_le_add_sub (show b.succ ≤ a.castSucc by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact lt_of_le_of_ne (not_lt.mp hba) (ω⁻¹.injective.ne hij.ne'))
    have h1 := hval a; rw [ha_eq, ite_eq_right ((hlt_q a).mp (by
      rw [ha_eq]; exact (show i.val < j.val from hij).trans hjb))] at h1
    have h2 := hval b; rw [hb_eq, ite_eq_right hb_lt] at h2
    have := hfe.castSucc_le_succ b; have ha1 := hfe.apply_le_val a.castSucc
    have ha2 := hfe.apply_le_val b.castSucc; rw [Fin.val_castSucc, Fin.val_succ] at hsub
    rw [Fin.val_castSucc] at ha1 ha2; have : i.val < j.val := hij; omega
  · have hcomp1 := finalExtension_rev_add φ j.castSucc
    have hcomp2 := finalExtension_rev_add φ j.succ
    rw [show (j.castSucc).rev = j.rev.succ from Fin.ext (by simp [Fin.val_rev]; omega),
      Fin.val_castSucc] at hcomp1
    rw [show (j.succ).rev = j.rev.castSucc from Fin.ext (by simp [Fin.val_rev]),
      Fin.val_succ] at hcomp2
    have : j.rev.val = 2 * q - 1 - j.val := by rw [Fin.val_rev]; omega
    have := hfe.castSucc_le_succ j; have := hfe.succ_le_castSucc_add_one j
    have := hfe.castSucc_le_succ j.rev; have := hfe.succ_le_castSucc_add_one j.rev
    have ha1 := hfe.apply_le_val j.castSucc; have ha2 := hfe.apply_le_val j.rev.castSucc
    rw [Fin.val_castSucc] at ha1 ha2; rw [hval j, hval j.rev]; split_ifs <;> omega

/-- Recovering `φ` from `symplecticWeylRepOfElementarySeq φ hφ`. -/
theorem elementarySeqOfSymplecticWeylRep_symplecticWeylRepOfElementarySeq {q : ℕ}
    (φ : Fin (q + 1) → ℕ) (hφ : IsElementarySeq φ) :
    elementarySeqOfSymplecticWeylRep (symplecticWeylRepOfElementarySeq φ hφ) = φ := by
  ext k
  have hge_q : ∀ j : Fin (2 * q),
      q ≤ (symplecticWeylRepOfElementarySeq φ hφ j).val ↔
        finalExtension φ j.castSucc < finalExtension φ j.succ := fun j ↦ by
    rw [val_symplecticWeylRepOfElementarySeq_apply φ hφ j]; split_ifs with h
    · simp [h]
    · have := sub_finalExtension_lt hφ h; omega
  rw [elementarySeqOfSymplecticWeylRep_apply, Equiv.Perm.bruhatRank_def]
  have hcard : (Finset.univ.filter fun j : Fin (2 * q) ↦
      j.val < k.val ∧ q ≤ (symplecticWeylRepOfElementarySeq φ hφ j).val).card =
      (Finset.univ.filter fun j : Fin q ↦ j.val < k.val ∧ stepIndicator φ j = true).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.val, by have := (Finset.mem_filter.mp hj).2.1; omega⟩)
      (fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj1, hj2⟩
        have hstep := (hge_q j).mp hj2
        rw [finalExtension_of_le φ (by dsimp; omega),
          finalExtension_of_le φ (by dsimp; omega)] at hstep
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, by simpa [stepIndicator_apply]⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin q → ℕ) h))
      (fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj1, hj2⟩
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1,
          (hge_q ⟨j.val, by omega⟩).mpr ?_⟩, Fin.ext rfl⟩
        rw [finalExtension_of_le φ (by dsimp; omega), finalExtension_of_le φ (by dsimp; omega)]
        exact of_decide_eq_true hj2)
  rw [hcard, show (Finset.univ.filter fun j : Fin q ↦ j.val < k.val ∧ stepIndicator φ j = true).card
      = elementarySeqOfBool (stepIndicator φ) k by
    rw [elementarySeqOfBool_apply]; simp only [Finset.sum_boole, Nat.cast_id]; congr 1; ext j; simp,
    hφ.elementarySeqOfBool_stepIndicator]

/-- Recovering a symplectic Weyl representative `ω` from `elementarySeqOfSymplecticWeylRep ω`. -/
theorem symplecticWeylRepOfElementarySeq_elementarySeqOfSymplecticWeylRep {q : ℕ}
    {ω : Equiv.Perm (Fin (2 * q))} (hω : IsSymplecticWeylRep q ω) :
    symplecticWeylRepOfElementarySeq (elementarySeqOfSymplecticWeylRep ω)
      (isElementarySeq_elementarySeqOfSymplecticWeylRep ω) = ω := by
  have hval_card : ∀ {σ : Equiv.Perm (Fin (2 * q))}, IsSymplecticWeylRep q σ →
      ∀ j : Fin (2 * q), (σ j).val < q →
        (Finset.univ.filter fun m : Fin (2 * q) ↦ m.val < j.val ∧ (σ m).val < q).card =
          (σ j).val := fun {σ} hσ j hj ↦ by
    rw [← Finset.card_range (σ j).val]
    refine Finset.card_bij (fun m _ ↦ (σ m).val) ?_ (fun _ _ _ _ h ↦ σ.injective (Fin.ext h)) ?_
    · intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨hm1, hm2⟩
      refine Finset.mem_range.mpr (by_contra fun hge ↦ ?_)
      have hinv := hσ.1 (σ j) (σ m)
        (lt_of_le_of_ne (not_lt.mp hge) (σ.injective.ne (Fin.lt_def.mpr hm1).ne')) hm2
      simp only [_root_.Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hinv
      exact lt_asymm (Fin.lt_def.mpr hm1) hinv
    · intro r hr; have hr' := Finset.mem_range.mp hr; let x : Fin (2 * q) := ⟨r, by omega⟩
      refine ⟨σ⁻¹ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [_root_.Equiv.Perm.inv_def] using hσ.1 x (σ j) (Fin.lt_def.mpr hr') hj,
        by simpa [x, _root_.Equiv.Perm.inv_def] using hr'.trans hj⟩,
        by simp [x, _root_.Equiv.Perm.inv_def]⟩
  set ω' := symplecticWeylRepOfElementarySeq (elementarySeqOfSymplecticWeylRep ω)
    (isElementarySeq_elementarySeqOfSymplecticWeylRep ω)
  have hω' : IsSymplecticWeylRep q ω' := isSymplecticWeylRep_symplecticWeylRepOfElementarySeq _ _
  have hseq : elementarySeqOfSymplecticWeylRep ω' = elementarySeqOfSymplecticWeylRep ω :=
    elementarySeqOfSymplecticWeylRep_symplecticWeylRepOfElementarySeq _ _
  have hlt_first : ∀ j : Fin (2 * q), j.val < q → ((ω' j).val < q ↔ (ω j).val < q) := fun j hj ↦ by
    have h0 := congrFun hseq ⟨j.val, by omega⟩; have h1 := congrFun hseq ⟨j.val + 1, by omega⟩
    simp only [elementarySeqOfSymplecticWeylRep_apply] at h0 h1
    rw [Equiv.Perm.bruhatRank_succ_left ω' j.isLt, Equiv.Perm.bruhatRank_succ_left ω j.isLt,
      Fin.eta, h0] at h1; split_ifs at h1 <;> omega
  have hlt_iff : ∀ j : Fin (2 * q), (ω' j).val < q ↔ (ω j).val < q := fun j ↦ by
    by_cases hj : j.val < q
    · exact hlt_first j hj
    · have := hlt_first j.rev (by rw [Fin.val_rev]; omega); have := hω'.2 j; have := hω.2 j; omega
  have hlt_eq : ∀ j : Fin (2 * q), (ω j).val < q → ω' j = ω j := fun j hj ↦ by
    apply Fin.ext; rw [← hval_card hω' j ((hlt_iff j).mpr hj), ← hval_card hω j hj]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_iff]
  ext j; by_cases hj : (ω j).val < q
  · exact congrArg Fin.val (hlt_eq j hj)
  · have heq := hlt_eq j.rev (by have := hω.2 j; omega)
    rw [hω'.apply_rev, hω.apply_rev, Fin.rev_inj] at heq; exact congrArg Fin.val heq

/-- **Canonical bijection between symplectic Weyl representatives `W_q ⊂ S_{2q}` and genus-`q`
Oort elementary sequences.** -/
@[expose]
noncomputable def symplecticWeylRepEquivElementarySeq (q : ℕ) :
    {ω : Equiv.Perm (Fin (2 * q)) // IsSymplecticWeylRep q ω} ≃
      {φ : Fin (q + 1) → ℕ // IsElementarySeq φ} where
  toFun ω := ⟨_, isElementarySeq_elementarySeqOfSymplecticWeylRep ω.1⟩
  invFun φ := ⟨_, isSymplecticWeylRep_symplecticWeylRepOfElementarySeq φ.1 φ.2⟩
  left_inv ω := Subtype.ext (symplecticWeylRepOfElementarySeq_elementarySeqOfSymplecticWeylRep ω.2)
  right_inv φ := Subtype.ext
    (elementarySeqOfSymplecticWeylRep_symplecticWeylRepOfElementarySeq φ.1 φ.2)

/-- Forward application of `PaperLib.EkedahlOort.symplecticWeylRepEquivElementarySeq`. -/
@[simp, grind =]
theorem symplecticWeylRepEquivElementarySeq_apply_coe {q : ℕ}
    (ω : {ω : Equiv.Perm (Fin (2 * q)) // IsSymplecticWeylRep q ω}) :
    (symplecticWeylRepEquivElementarySeq q ω : Fin (q + 1) → ℕ) =
      elementarySeqOfSymplecticWeylRep ω.1 := rfl

/-- Inverse application of `PaperLib.EkedahlOort.symplecticWeylRepEquivElementarySeq`. -/
@[simp, grind =]
theorem symplecticWeylRepEquivElementarySeq_symm_apply_coe {q : ℕ}
    (φ : {φ : Fin (q + 1) → ℕ // IsElementarySeq φ}) :
    ((symplecticWeylRepEquivElementarySeq q).symm φ : Equiv.Perm (Fin (2 * q))) =
      symplecticWeylRepOfElementarySeq φ.1 φ.2 := rfl

/-- **Exact cardinality of symplectic Weyl representatives**: `|W_q| = 2 ^ q`. -/
theorem card_symplecticWeylRep (q : ℕ) :
    Nat.card {ω : Equiv.Perm (Fin (2 * q)) // IsSymplecticWeylRep q ω} = 2 ^ q := by
  rw [Nat.card_congr (symplecticWeylRepEquivElementarySeq q), card_elementarySeq]

/-- Positive and negative non-vacuity witnesses for `PaperLib.CoxeterSystem.HeClosureLE` on `S_4`.
-/
theorem exists_heClosureLE_and_not_permCoxeterSystem_four :
    (∃ w w' : Equiv.Perm (Fin 4), w ≠ w' ∧
      CoxeterSystem.HeClosureLE (TauCeti.permCoxeterSystem 4) (unitaryParabolicSet 4 2)
        (unitaryParabolicLongest 4 2) w w') ∧
    (∃ w w' : Equiv.Perm (Fin 4),
      ¬ CoxeterSystem.HeClosureLE (TauCeti.permCoxeterSystem 4) (unitaryParabolicSet 4 2)
        (unitaryParabolicLongest 4 2) w w') := by
  refine ⟨⟨1, (TauCeti.permCoxeterSystem 4).simple 1, fun h ↦ by
      have := congrArg (TauCeti.permCoxeterSystem 4).length h; simp at this,
    CoxeterSystem.HeClosureLE.of_bruhatLE (unitaryParabolicLongest_mul_self 4 2)
      ((TauCeti.permCoxeterSystem 4).one_bruhatLE _)⟩,
    ⟨(TauCeti.permCoxeterSystem 4).simple 1, 1, fun ⟨h, hh, hle⟩ ↦ ?_⟩⟩
  rw [(TauCeti.permCoxeterSystem 4).bruhatLE_one_iff, CoxeterSystem.heAction_def] at hle
  set s := (TauCeti.permCoxeterSystem 4).simple 1; set w₀ := unitaryParabolicLongest 4 2
  have hw₀ : w₀ * w₀ = 1 := unitaryParabolicLongest_mul_self 4 2
  have hmul : s = h⁻¹ * w₀ * h * w₀ := by
    have h1 := congrArg (fun x ↦ h⁻¹ * x * (w₀ * h * w₀)) hle
    simp only [mul_one, mul_assoc, inv_mul_cancel_left] at h1
    rw [← mul_assoc w₀ w₀, hw₀, one_mul, inv_mul_cancel_left, hw₀, mul_one] at h1
    simpa only [mul_assoc] using h1
  have h1 := (mem_parabolic_unitaryParabolicSet_iff.mp (hmul ▸
    mul_mem (mul_mem (mul_mem (inv_mem hh) (unitaryParabolicLongest_mem_parabolic 4 2)) hh)
      (unitaryParabolicLongest_mem_parabolic 4 2)) 1).mpr (by decide)
  rw [show s = TauCeti.BraidGroup.transposition (1 : Fin 3) from TauCeti.permCoxeterSystem_simple 1,
    TauCeti.BraidGroup.val_transposition_apply] at h1; simp at h1

/-- Positive and negative non-vacuity witnesses for `PaperLib.EkedahlOort.IsSymplecticWeylRep` at
`q = 2`. -/
theorem exists_isSymplecticWeylRep_and_not_two :
    (∃ ω : Equiv.Perm (Fin 4), IsSymplecticWeylRep 2 ω ∧ ω ≠ 1) ∧
      (∃ ω : Equiv.Perm (Fin 4), ¬ IsSymplecticWeylRep 2 ω) := by
  refine ⟨⟨(TauCeti.permCoxeterSystem 4).simple 1, ⟨fun i j hij hj ↦ ?_, fun i ↦ ?_⟩, fun h ↦ by
      have := congrArg (TauCeti.permCoxeterSystem 4).length h; simp at this⟩,
    ⟨(TauCeti.permCoxeterSystem 4).simple 0, fun h ↦ ?_⟩⟩
  · rw [_root_.CoxeterSystem.inv_simple, TauCeti.permCoxeterSystem_simple, Fin.lt_def,
      TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_transposition_apply, Fin.val_rev]; fin_cases i <;> decide
  · have h0 := h.2 0; rw [TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply,
      Fin.val_rev] at h0; simp at h0

/-- Positive and negative non-vacuity witnesses for `PaperLib.EkedahlOort.IsUnitaryWeylRep` on
`S_4`. -/
theorem exists_isUnitaryWeylRep_and_not_four :
    (∃ w : Equiv.Perm (Fin 4), IsUnitaryWeylRep 4 2 w ∧ w ≠ 1) ∧
      (∃ w : Equiv.Perm (Fin 4), ¬ IsUnitaryWeylRep 4 2 w) := by
  obtain ⟨ω, hω, hne⟩ := exists_isSymplecticWeylRep_and_not_two.1
  refine ⟨⟨ω, hω.isUnitaryWeylRep, hne⟩, ⟨(TauCeti.permCoxeterSystem 4).simple 0, fun h ↦ ?_⟩⟩
  rw [isUnitaryWeylRep_def, CoxeterSystem.isLeftMinimalCosetRep_iff] at h
  exact h 0 (by simp [unitaryParabolicSet]) (by simp [_root_.CoxeterSystem.isLeftDescent_iff])

end PaperLib.EkedahlOort
