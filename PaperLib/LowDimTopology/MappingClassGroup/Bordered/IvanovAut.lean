module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.Bordered.Orientation

/-!
# Ivanov Automorphism Theorem for Once-Punctured Mapping Class Groups

This module states the Ivanov automorphism theorem identifying the extended mapping class group
$\mathrm{Mod}^\pm(\Sigma_{g,1})$ with $\mathrm{Aut}(\mathrm{Mod}^+(\Sigma_{g,1}))$ via
conjugation for every genus $g \ge 2$, derives its standard corollaries, and establishes two
companions proved under standard Lean axioms: the genus-$1$ sharpness counterexample on
$\mathrm{SL}_2(\mathbb{Z}) \trianglelefteq \mathrm{GL}_2(\mathbb{Z})$ and the complete-group
base case $\mathrm{Aut}(\mathfrak{S}_3) \cong \mathfrak{S}_3$.

## Main definitions

- `PaperLib.TopologicalSpace.conjPuncturedAutEquiv`: for `2 ≤ g`, the conjugation isomorphism
  `Homeomorph.MappingClassGroup (StandardSurface g 0 1) ≃* MulAut (orientedPuncturedMod g)`.
- `PaperLib.TopologicalSpace.conjGL2Aut`: conjugation homomorphism from `GL₂(ℤ)` to
  `MulAut (SL₂(ℤ))`.

## Main results

- `PaperLib.TopologicalSpace.ivanov_aut_orientedPuncturedMod`: canonical megatheorem asserting
  that `conjPuncturedAut g` is bijective for `2 ≤ g`.
- `PaperLib.TopologicalSpace.conjPuncturedAut_injective`,
  `PaperLib.TopologicalSpace.conjPuncturedAut_surjective`,
  `PaperLib.TopologicalSpace.conjPuncturedAut_eq_one_iff`,
  `PaperLib.TopologicalSpace.conjPuncturedAutEquiv_apply`,
  `PaperLib.TopologicalSpace.aut_orientedPuncturedMod_eq_inner_or_conjRefl`,
  `PaperLib.TopologicalSpace.center_orientedPuncturedMod_eq_bot`,
  `PaperLib.TopologicalSpace.conjPuncturedAut_conjReflPunctured_not_inner`:
  `@[megatheorem_corollary]` consequences of `ivanov_aut_orientedPuncturedMod`.
- `PaperLib.TopologicalSpace.coe_conjGL2Aut_apply`,
  `PaperLib.TopologicalSpace.mem_ker_conjGL2Aut_iff`,
  `PaperLib.TopologicalSpace.conjGL2Aut_neg_one`,
  `PaperLib.TopologicalSpace.not_injective_conjGL2Aut_sl2`: genus-$1$ sharpness counterexample for
  `SL₂(ℤ) ◁ GL₂(ℤ)` proved under standard Lean axioms.
- `PaperLib.TopologicalSpace.bijective_conj_perm_fin3`: complete-group base case
  `Aut(Perm (Fin 3)) ≅ Perm (Fin 3)` proved under standard Lean axioms.

## References

- N. V. Ivanov, *Automorphisms of complexes of curves and of Teichmüller spaces*,
  *Internat. Math. Res. Notices* (1997), no. 14, 651–666, Theorem 2 (with Theorem 1 establishing
  curve-complex automorphism rigidity for $g \ge 2$ and Theorem 2 establishing the finite-index
  and mapping class group automorphism theorem).
- N. V. Ivanov, *Automorphisms of Teichmüller modular groups*, in
  *Topology and Geometry — Rohlin Seminar*, Lecture Notes in Math., vol. 1346, Springer, Berlin,
  1988, pp. 199–270, DOI `10.1007/BFb0082778`.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Math. Ser., vol. 49,
  Princeton University Press, Princeton, NJ, 2012 (copyright 2011), Chapter 8,
  ISBN `978-0-691-14794-9`, DOI `10.1515/9781400839049`.
- N. V. Ivanov, *Mapping Class Groups*, in *Handbook of Geometric Topology*, North-Holland,
  Amsterdam, 2002, pp. 523–633, DOI `10.1016/B978-044482432-5/50013-5`.

Complementary references with distinct scopes (not proving the $g \ge 2$ once-punctured case):

- J. D. McCarthy, *Automorphisms of surface mapping class groups. A recent theorem of N. Ivanov*,
  *Invent. Math.* 84 (1986), 49–71, DOI `10.1007/BF01388732` (closed surfaces of genus $g \ge 3$).
- M. Korkmaz, *Automorphisms of complexes of curves on punctured spheres and on punctured tori*,
  *Topology Appl.* 95 (1999), no. 2, 85–111, DOI `10.1016/S0166-8641(97)00278-2` (low-genus cases
  $g = 0, 1$: Theorem 1 for curve complexes and Theorem 2 for mapping class group automorphisms).
-/

public section

open TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### 1. Inner Conjugation Helper -/

private lemma conjPuncturedAut_coe (g : ℕ) (γ : orientedPuncturedMod g) :
    conjPuncturedAut g γ.1 = MulAut.conj γ := by
  ext x : 1; apply Subtype.ext
  rw [coe_conjPuncturedAut_apply, MulAut.conj_apply]; rfl

/-! ### 2. Canonical Megatheorem: Ivanov Automorphism Theorem -/

/-- **Ivanov Automorphism Theorem for Once-Punctured Surfaces**: for every genus `g ≥ 2`, the
conjugation homomorphism `conjPuncturedAut g` from the extended once-punctured mapping class group
$\mathrm{Mod}^\pm(\Sigma_{g,1})$ to $\mathrm{Aut}(\mathrm{Mod}^+(\Sigma_{g,1}))$ is bijective.

References:
- N. V. Ivanov, *Automorphisms of complexes of curves and of Teichmüller spaces*,
  *Internat. Math. Res. Notices* (1997), no. 14, 651–666, Theorem 2 (with Theorem 1 establishing
  curve-complex automorphism rigidity for $g \ge 2$ and Theorem 2 establishing the finite-index
  and mapping class group automorphism theorem).
- N. V. Ivanov, *Automorphisms of Teichmüller modular groups*, in
  *Topology and Geometry — Rohlin Seminar*, Lecture Notes in Math., vol. 1346, Springer, Berlin,
  1988, pp. 199–270, DOI `10.1007/BFb0082778`.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Math. Ser., vol. 49,
  Princeton University Press, Princeton, NJ, 2012 (copyright 2011), Chapter 8,
  ISBN `978-0-691-14794-9`, DOI `10.1515/9781400839049`.
- N. V. Ivanov, *Mapping Class Groups*, in *Handbook of Geometric Topology*, North-Holland,
  Amsterdam, 2002, pp. 523–633, DOI `10.1016/B978-044482432-5/50013-5`. -/
megatheorem ivanov_aut_orientedPuncturedMod (g : ℕ) (hg : 2 ≤ g) :
    Function.Bijective (conjPuncturedAut g)

-- Non-degenerate domain witness for all `g ≥ 2` proved strictly under standard Lean axioms.
private theorem orientedPuncturedMod_domain_witness (g : ℕ) (hg : 2 ≤ g) :
    2 ≤ g ∧ (orientedPuncturedMod g).index = 2 ∧
      conjReflPunctured g ≠ 1 ∧ conjReflPunctured g ∉ orientedPuncturedMod g ∧
      conjReflPunctured g ^ 2 = 1 :=
  ⟨hg, index_orientedPuncturedMod g,
    fun h ↦ conjReflPunctured_notMem_orientedPuncturedMod g (by rw [h]; exact one_mem _),
    conjReflPunctured_notMem_orientedPuncturedMod g, conjReflPunctured_sq g⟩

example : 2 ≤ 2 ∧ (orientedPuncturedMod 2).index = 2 ∧
    conjReflPunctured 2 ≠ 1 ∧ conjReflPunctured 2 ∉ orientedPuncturedMod 2 ∧
    conjReflPunctured 2 ^ 2 = 1 :=
  orientedPuncturedMod_domain_witness 2 le_rfl

/-! ### 3. Standard Corollaries of the Ivanov Automorphism Theorem -/

/-- For `g ≥ 2`, `conjPuncturedAut g` is injective. -/
@[megatheorem_corollary]
theorem conjPuncturedAut_injective (g : ℕ) (hg : 2 ≤ g) :
    Function.Injective (conjPuncturedAut g) :=
  (ivanov_aut_orientedPuncturedMod g hg).1

/-- For `g ≥ 2`, `conjPuncturedAut g` is surjective. -/
@[megatheorem_corollary]
theorem conjPuncturedAut_surjective (g : ℕ) (hg : 2 ≤ g) :
    Function.Surjective (conjPuncturedAut g) :=
  (ivanov_aut_orientedPuncturedMod g hg).2

/-- For `g ≥ 2`, `conjPuncturedAut g y = 1` if and only if `y = 1`. -/
@[megatheorem_corollary]
theorem conjPuncturedAut_eq_one_iff (g : ℕ) (hg : 2 ≤ g)
    (y : Homeomorph.MappingClassGroup (StandardSurface g 0 1)) :
    conjPuncturedAut g y = 1 ↔ y = 1 :=
  ⟨fun h ↦ conjPuncturedAut_injective g hg (by simpa [map_one] using h),
    fun h ↦ by simp [h]⟩

/-- For `g ≥ 2`, the conjugation isomorphism
`Homeomorph.MappingClassGroup (StandardSurface g 0 1) ≃* MulAut (orientedPuncturedMod g)`. -/
@[megatheorem_corollary]
noncomputable def conjPuncturedAutEquiv (g : ℕ) (hg : 2 ≤ g) :
    Homeomorph.MappingClassGroup (StandardSurface g 0 1) ≃* MulAut (orientedPuncturedMod g) :=
  MulEquiv.ofBijective (conjPuncturedAut g) (ivanov_aut_orientedPuncturedMod g hg)

/-- Evaluation of `conjPuncturedAutEquiv g hg` agrees with `conjPuncturedAut g`. -/
@[megatheorem_corollary]
theorem conjPuncturedAutEquiv_apply (g : ℕ) (hg : 2 ≤ g)
    (y : Homeomorph.MappingClassGroup (StandardSurface g 0 1)) :
    conjPuncturedAutEquiv g hg y = conjPuncturedAut g y := by rfl

/-- For `g ≥ 2`, every automorphism of `orientedPuncturedMod g` is either inner or the composite of
an inner automorphism with conjugation by the orientation-reversing reflection
`conjReflPunctured g`. -/
@[megatheorem_corollary]
theorem aut_orientedPuncturedMod_eq_inner_or_conjRefl (g : ℕ) (hg : 2 ≤ g)
    (α : MulAut (orientedPuncturedMod g)) :
    (∃ γ : orientedPuncturedMod g, α = MulAut.conj γ) ∨
      (∃ γ : orientedPuncturedMod g,
        α = MulAut.conj γ * conjPuncturedAut g (conjReflPunctured g)) := by
  obtain ⟨h, rfl⟩ := conjPuncturedAut_surjective g hg α
  rcases Int.units_eq_one_or (puncturedOrientationHom g h) with hpos | hneg
  · let γ : orientedPuncturedMod g := ⟨h, (mem_orientedPuncturedMod_iff g h).mpr hpos⟩
    exact Or.inl ⟨γ, conjPuncturedAut_coe g γ⟩
  · right
    have hmem : h * conjReflPunctured g ∈ orientedPuncturedMod g := by
      rw [mem_orientedPuncturedMod_iff, map_mul, hneg, puncturedOrientationHom_conjReflPunctured]
      decide
    let γ : orientedPuncturedMod g := ⟨h * conjReflPunctured g, hmem⟩
    refine ⟨γ, ?_⟩
    have hh : h = γ.1 * conjReflPunctured g := by
      change h = h * conjReflPunctured g * conjReflPunctured g
      rw [mul_assoc, ← sq, conjReflPunctured_sq, mul_one]
    conv_lhs => rw [hh]
    rw [map_mul, conjPuncturedAut_coe]

/-- For `g ≥ 2`, the oriented punctured mapping class group `orientedPuncturedMod g` has trivial
center. -/
@[megatheorem_corollary]
theorem center_orientedPuncturedMod_eq_bot (g : ℕ) (hg : 2 ≤ g) :
    Subgroup.center (orientedPuncturedMod g) = ⊥ := by
  rw [eq_bot_iff]
  intro γ hγ
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply conjPuncturedAut_injective g hg
  rw [conjPuncturedAut_coe, OneMemClass.coe_one, map_one]
  ext x : 1
  rw [MulAut.conj_apply, MulAut.one_apply]
  exact mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_center_iff.mp hγ x).symm)

/-- For `g ≥ 2`, conjugation by the orientation-reversing reflection `conjReflPunctured g` is an
outer automorphism of `orientedPuncturedMod g`. -/
@[megatheorem_corollary]
theorem conjPuncturedAut_conjReflPunctured_not_inner (g : ℕ) (hg : 2 ≤ g) :
    ¬ ∃ γ : orientedPuncturedMod g,
      conjPuncturedAut g (conjReflPunctured g) = MulAut.conj γ := by
  rintro ⟨γ, hγ⟩
  rw [← conjPuncturedAut_coe] at hγ
  exact conjReflPunctured_notMem_orientedPuncturedMod g
    ((conjPuncturedAut_injective g hg hγ) ▸ γ.2)

/-! ### 4. Genus-1 Sharpness Counterexample (`SL₂(ℤ) ◁ GL₂(ℤ)`) -/

private lemma det_conj_sl2 (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (A.1 * M.1 * (A⁻¹).1).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, M.prop, mul_one, mul_comm, ← Matrix.det_mul]
  change (A⁻¹ * A).1.det = 1
  rw [inv_mul_cancel, Units.val_one, Matrix.det_one]

/-- Conjugation action of `GL₂(ℤ)` on its normal index-`2` subgroup `SL₂(ℤ)`. -/
def conjGL2Aut :
    Matrix.GeneralLinearGroup (Fin 2) ℤ →* MulAut (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  toFun A :=
    { toFun := fun M ↦ ⟨A.1 * M.1 * (A⁻¹).1, det_conj_sl2 A M⟩
      invFun := fun M ↦ ⟨(A⁻¹).1 * M.1 * A.1, by simpa using det_conj_sl2 A⁻¹ M⟩
      left_inv := fun M ↦ Subtype.ext (by
        change (A⁻¹).1 * (A.1 * M.1 * (A⁻¹).1) * A.1 = M.1; simp [Matrix.mul_assoc])
      right_inv := fun M ↦ Subtype.ext (by
        change A.1 * ((A⁻¹).1 * M.1 * A.1) * (A⁻¹).1 = M.1; simp [Matrix.mul_assoc])
      map_mul' := fun M₁ M₂ ↦ Subtype.ext (by
        change A.1 * (M₁.1 * M₂.1) * (A⁻¹).1 = (A.1 * M₁.1 * (A⁻¹).1) * (A.1 * M₂.1 * (A⁻¹).1)
        simp [Matrix.mul_assoc]) }
  map_one' := by
    ext M : 1; apply Subtype.ext
    change (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 * M.1 *
      ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ)⁻¹).1 = M.1
    simp
  map_mul' A₁ A₂ := by
    ext M : 1; apply Subtype.ext
    change (A₁ * A₂).1 * M.1 * ((A₁ * A₂)⁻¹).1 = A₁.1 * (A₂.1 * M.1 * (A₂⁻¹).1) * (A₁⁻¹).1
    simp [mul_inv_rev, Matrix.mul_assoc]

/-- Underlying `2 × 2` integer matrix of `conjGL2Aut A M`. -/
@[simp, grind =]
theorem coe_conjGL2Aut_apply (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((conjGL2Aut A M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (A : Matrix (Fin 2) (Fin 2) ℤ) * M * (A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) := by rfl

private def sl2UpperShear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1, by rw [Matrix.det_fin_two]; decide⟩

private def sl2LowerShear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1, by rw [Matrix.det_fin_two]; decide⟩

/-- The kernel of the conjugation action `conjGL2Aut : GL₂(ℤ) →* MulAut (SL₂(ℤ))` is precisely
`{1, -1}` (the center `{±I₂}` of `GL₂(ℤ)`). -/
theorem mem_ker_conjGL2Aut_iff (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    A ∈ conjGL2Aut.ker ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    rw [MonoidHom.mem_ker] at hA
    have hcomm : ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℤ, A.1 * M.1 = M.1 * A.1 := fun M ↦ by
      have hM : (conjGL2Aut A M).1 = M.1 := by rw [hA, MulAut.one_apply]
      rw [coe_conjGL2Aut_apply] at hM
      calc A.1 * M.1 = (A.1 * M.1 * (A⁻¹).1) * A.1 := by simp [Matrix.mul_assoc]
        _ = M.1 * A.1 := by rw [hM]
    have hU00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) (hcomm sl2UpperShear)
    have hU01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) (hcomm sl2UpperShear)
    have hV00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) (hcomm sl2LowerShear)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2UpperShear, sl2LowerShear,
      Matrix.of_apply] at hU00 hU01 hV00
    have hc : A.1 1 0 = 0 := by omega
    have hb : A.1 0 1 = 0 := by omega
    have had : A.1 0 0 = A.1 1 1 := by omega
    have hdet : A.1.det * (A⁻¹).1.det = 1 := by
      rw [← Matrix.det_mul]; change (A * A⁻¹).1.det = 1
      rw [mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hdet_eq : A.1.det = A.1 0 0 * A.1 0 0 := by
      rw [Matrix.det_fin_two, hb, hc, had]; ring
    have ha_unit : IsUnit (A.1 0 0) :=
      isUnit_iff_exists_inv.mpr ⟨A.1 0 0 * (A⁻¹).1.det, by rw [← mul_assoc, ← hdet_eq, hdet]⟩
    rcases Int.isUnit_iff.mp ha_unit with ha1 | ham1
    · exact Or.inl (Units.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, ← had]))
    · exact Or.inr (Units.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ham1, hb, hc, ← had]))
  · rintro (rfl | rfl)
    · exact one_mem _
    · rw [MonoidHom.mem_ker]
      ext M : 1; apply Subtype.ext
      rw [coe_conjGL2Aut_apply, MulAut.one_apply]; simp

/-- The central involution `-I₂ ∈ GL₂(ℤ)` acts trivially on `SL₂(ℤ)` by conjugation. -/
theorem conjGL2Aut_neg_one : conjGL2Aut (-1) = 1 :=
  (mem_ker_conjGL2Aut_iff (-1)).mpr (Or.inr rfl)

/-- Sharpness of the genus bound `2 ≤ g` in `ivanov_aut_orientedPuncturedMod`: at genus `1`,
the conjugation action `conjGL2Aut` of `GL₂(ℤ)` on `SL₂(ℤ)` is not injective because `-I₂` acts
trivially by conjugation. -/
theorem not_injective_conjGL2Aut_sl2 : ¬ Function.Injective conjGL2Aut := by
  intro hinj
  have heq : (-1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) = 1 :=
    hinj (by rw [map_one, conjGL2Aut_neg_one])
  have h00 := congrArg (fun B : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ B.1 0 0) heq
  simp at h00

/-! ### 5. Complete-Group Base Case (`Perm (Fin 3)`) -/

private def fin3Transp : Fin 3 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => Equiv.swap 1 2
  | ⟨1, _⟩ => Equiv.swap 0 2
  | ⟨2, _⟩ => Equiv.swap 0 1

private lemma fin3Transp_injective : Function.Injective fin3Transp := by decide

private lemma fin3_orderTwo_iff :
    ∀ x : Equiv.Perm (Fin 3), (x ≠ 1 ∧ x * x = 1) ↔ ∃ i : Fin 3, x = fin3Transp i := by decide

private lemma conj_fin3Transp :
    ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3), σ * fin3Transp i * σ⁻¹ = fin3Transp (σ i) := by decide

private lemma perm_fin3_cases :
    ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = fin3Transp 0 ∨ x = fin3Transp 1 ∨ x = fin3Transp 2 ∨
      x = fin3Transp 0 * fin3Transp 1 ∨ x = fin3Transp 1 * fin3Transp 0 := by decide

private lemma perm_fin3_center_trivial :
    ∀ g : Equiv.Perm (Fin 3), (∀ x : Equiv.Perm (Fin 3), g * x * g⁻¹ = x) → g = 1 := by decide

/-- Complete-group base case proved under standard Lean axioms: the symmetric group
`Equiv.Perm (Fin 3)` is a complete non-abelian group whose conjugation homomorphism `MulAut.conj`
is bijective. -/
theorem bijective_conj_perm_fin3 :
    Function.Bijective (MulAut.conj (G := Equiv.Perm (Fin 3))) := by
  constructor
  · intro σ τ hστ
    have hmul : ∀ x : Equiv.Perm (Fin 3), (τ⁻¹ * σ) * x * (τ⁻¹ * σ)⁻¹ = x := fun x ↦ by
      have hx : σ * x * σ⁻¹ = τ * x * τ⁻¹ := by
        simpa [MulAut.conj_apply] using DFunLike.congr_fun hστ x
      calc (τ⁻¹ * σ) * x * (τ⁻¹ * σ)⁻¹
          = τ⁻¹ * (σ * x * σ⁻¹) * τ := by group
        _ = τ⁻¹ * (τ * x * τ⁻¹) * τ := by rw [hx]
        _ = x := by group
    exact (inv_mul_eq_one.mp (perm_fin3_center_trivial (τ⁻¹ * σ) hmul)).symm
  · intro α
    have hex : ∀ i : Fin 3, ∃ j : Fin 3, α (fin3Transp i) = fin3Transp j := fun i ↦ by
      have hi := (fin3_orderTwo_iff (fin3Transp i)).mpr ⟨i, rfl⟩
      refine (fin3_orderTwo_iff (α (fin3Transp i))).mp ⟨fun h1 ↦ hi.1
        (α.injective (h1.trans (map_one α).symm)), by rw [← map_mul, hi.2, map_one]⟩
    choose f hf using hex
    have hf_inj : Function.Injective f := fun i j hij ↦
      fin3Transp_injective (α.injective (by rw [hf i, hf j, hij]))
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσ : ∀ i : Fin 3, MulAut.conj σ (fin3Transp i) = α (fin3Transp i) := fun i ↦ by
      rw [MulAut.conj_apply, conj_fin3Transp, hf i]; rfl
    refine ⟨σ, ?_⟩
    ext x : 1
    rcases perm_fin3_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact hσ 0
    · exact hσ 1
    · exact hσ 2
    · rw [map_mul, map_mul, hσ 0, hσ 1]
    · rw [map_mul, map_mul, hσ 1, hσ 0]

end PaperLib.TopologicalSpace
