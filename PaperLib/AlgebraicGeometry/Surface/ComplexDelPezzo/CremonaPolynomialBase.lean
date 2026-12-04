module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.GeneralPosition
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.WeylGroup

import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Coordinate-Torus Cremona Transforms and Polynomial Multiplicity Spaces

On $\mathbb{P}^2(\mathbb{C}) = \mathbb{P}\,\mathbb{C}(\mathrm{Fin}\,3 \to \mathbb{C})$, the
standard quadratic Cremona involution
$\mathrm{Cr} : [X_0 : X_1 : X_2] \mapsto [X_1 X_2 : X_0 X_2 : X_0 X_1]$ pulls back homogeneous
polynomials of degree $d$ with multiplicities $\ge m_k$ at the three coordinate vertices
$p_0, p_1, p_2$ to polynomials divisible by $X_0^{m_0} X_1^{m_1} X_2^{m_2}$. Factoring out this
monomial defines the strict-transform operator $\mathcal{T}_{d, m}$ establishing mutually inverse
$\mathbb{C}$-linear isomorphisms $V_p(d, m) \simeq V_{p'}(d', m')$ along the Picard reflection
$s_{0, 1, 2}$ when $p_0, p_1, p_2$ are the coordinate vertices and $p_j$ ($j \ge 3$) lie in the
open coordinate torus.

## Main declarations

* `AlgebraicGeometry.stdThreePoints`, `AlgebraicGeometry.polyMultiplicitySpace`,
  `AlgebraicGeometry.polyMultiplicitySpaceLinearEquiv`,
  `AlgebraicGeometry.polyMultiplicitySpacePermEquiv`,
  `AlgebraicGeometry.hasProjMultiplicityAtLeast_stdThreePoints_iff`,
  `AlgebraicGeometry.coeff_eq_zero_of_hasProjMultiplicityAtLeast_stdThreePoints`.
* `AlgebraicGeometry.cremonaPullback`, `AlgebraicGeometry.cremonaStrictTransform`,
  `AlgebraicGeometry.cremonaStrictTransformLinearMap`,
  `AlgebraicGeometry.monomial_mul_cremonaStrictTransform`,
  `AlgebraicGeometry.isHomogeneous_cremonaStrictTransform`,
  `AlgebraicGeometry.hasProjMultiplicityAtLeast_cremonaStrictTransform_vertex`,
  `AlgebraicGeometry.cremonaStrictTransform_cremonaStrictTransform`.
* `AlgebraicGeometry.IsInCoordTorus`, `AlgebraicGeometry.cremonaPoint`,
  `AlgebraicGeometry.hasProjMultiplicityAtLeast_cremonaStrictTransform_iff_of_isInCoordTorus`,
  `AlgebraicGeometry.hasProjMultiplicityAtLeast_cremonaStrictTransform_of_isInCoordTorus`,
  `AlgebraicGeometry.stdCremonaPoints`, `AlgebraicGeometry.stdCremonaPolyEquiv`,
  `AlgebraicGeometry.finrank_polyMultiplicitySpace_stdCremonaPoints`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace AlgebraicGeometry

section MultiplicitySpace

private lemma single_one_ne_zero_fin_three (k : Fin 3) : (Pi.single k 1 : Fin 3 → ℂ) ≠ 0 :=
  fun h ↦ (one_ne_zero (α := ℂ)) (by simpa using congrFun h k)

/-- Standard coordinate vertices $p_0 = [1:0:0], p_1 = [0:1:0], p_2 = [0:0:1]$ in
$\mathbb{P}^2(\mathbb{C})$. -/
noncomputable def stdThreePoints (k : Fin 3) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (Pi.single k 1) (single_one_ne_zero_fin_three k)

/-- Definitional unfolding of `stdThreePoints`. -/
theorem stdThreePoints_def (k : Fin 3) :
    stdThreePoints k =
      Projectivization.mk ℂ (Pi.single k 1)
        (fun h ↦ (one_ne_zero (α := ℂ)) (by simpa using congrFun h k)) := by rfl

/-- Each `stdThreePoints k` agrees with `stdFourPoints k.castSucc`. -/
theorem stdThreePoints_eq_stdFourPoints_castSucc (k : Fin 3) :
    stdThreePoints k = stdFourPoints k.castSucc := by
  rw [stdThreePoints_def, stdFourPoints_def, Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  rw [one_smul]
  fin_cases k <;> (ext j; fin_cases j <;> simp [stdFourPointsVec_def])

/-- The standard coordinate vertices `stdThreePoints` lie in del Pezzo general position. -/
theorem isInDelPezzoGeneralPosition_stdThreePoints :
    IsInDelPezzoGeneralPosition stdThreePoints := by
  have heq : stdThreePoints = stdFourPoints ∘ Fin.castSucc :=
    funext stdThreePoints_eq_stdFourPoints_castSucc
  rw [heq]
  exact isInDelPezzoGeneralPosition_stdFourPoints.comp_embedding
    ⟨Fin.castSucc, Fin.castSucc_injective 3⟩

/-- The three coordinate vertices `stdThreePoints` are pairwise distinct. -/
theorem injective_stdThreePoints : Function.Injective stdThreePoints :=
  isInDelPezzoGeneralPosition_stdThreePoints.injective

private lemma foldr_pderiv_add (l : List (Fin 3)) (F G : MvPolynomial (Fin 3) ℂ) :
    l.foldr (fun i q ↦ MvPolynomial.pderiv i q) (F + G) =
      l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F +
        l.foldr (fun i q ↦ MvPolynomial.pderiv i q) G := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, ih, map_add]

private lemma foldr_pderiv_smul (l : List (Fin 3)) (c : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    l.foldr (fun i q ↦ MvPolynomial.pderiv i q) (c • F) =
      c • l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, ih]

/-- Projective formal multiplicity is closed under addition. -/
theorem HasProjMultiplicityAtLeast.add {F G : MvPolynomial (Fin 3) ℂ}
    {p : ℙ ℂ (Fin 3 → ℂ)} {m : ℕ}
    (hF : HasProjMultiplicityAtLeast F p m) (hG : HasProjMultiplicityAtLeast G p m) :
    HasProjMultiplicityAtLeast (F + G) p m := by
  rw [hasProjMultiplicityAtLeast_def] at hF hG ⊢
  intro v hv hv0 l hl
  rw [foldr_pderiv_add, map_add, hF v hv hv0 l hl, hG v hv hv0 l hl, add_zero]

/-- Projective formal multiplicity is closed under scalar multiplication. -/
theorem HasProjMultiplicityAtLeast.smul {F : MvPolynomial (Fin 3) ℂ}
    {p : ℙ ℂ (Fin 3 → ℂ)} {m : ℕ} (c : ℂ)
    (hF : HasProjMultiplicityAtLeast F p m) :
    HasProjMultiplicityAtLeast (c • F) p m := by
  rw [hasProjMultiplicityAtLeast_def] at hF ⊢
  intro v hv hv0 l hl
  rw [foldr_pderiv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    hF v hv hv0 l hl, mul_zero]

/-- Subspace $V_p(d, m) \subseteq \mathbb{C}[X_0, X_1, X_2]$ of homogeneous polynomials of
degree $d$ having projective formal multiplicity at least $m_i$ at $p_i$ for every $i$. -/
noncomputable def polyMultiplicitySpace {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ)
    (m : Fin r → ℕ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) where
  carrier := {F | F.IsHomogeneous d ∧ ∀ i : Fin r, HasProjMultiplicityAtLeast F (pts i) (m i)}
  zero_mem' := ⟨(MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d).zero_mem,
    fun i ↦ hasProjMultiplicityAtLeast_zero_left (pts i) (m i)⟩
  add_mem' hF hG := ⟨hF.1.add hG.1, fun i ↦ (hF.2 i).add (hG.2 i)⟩
  smul_mem' c F hF := ⟨by rw [MvPolynomial.smul_eq_C_mul]; exact hF.1.C_mul c,
    fun i ↦ (hF.2 i).smul c⟩

/-- Definitional carrier of `polyMultiplicitySpace`. -/
theorem polyMultiplicitySpace_def {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ)
    (m : Fin r → ℕ) :
    (polyMultiplicitySpace pts d m : Set (MvPolynomial (Fin 3) ℂ)) =
      {F | F.IsHomogeneous d ∧ ∀ i : Fin r, HasProjMultiplicityAtLeast F (pts i) (m i)} := by rfl

@[simp, grind =] theorem mem_polyMultiplicitySpace_iff {r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} {d : ℕ} {m : Fin r → ℕ} {F : MvPolynomial (Fin 3) ℂ} :
    F ∈ polyMultiplicitySpace pts d m ↔
      F.IsHomogeneous d ∧ ∀ i : Fin r, HasProjMultiplicityAtLeast F (pts i) (m i) := by rfl

/-- `polyMultiplicitySpace pts d m` is a submodule of `MvPolynomial.homogeneousSubmodule`. -/
theorem polyMultiplicitySpace_le_homogeneousSubmodule {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    (d : ℕ) (m : Fin r → ℕ) :
    polyMultiplicitySpace pts d m ≤ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d :=
  fun _ hF ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr hF.1

/-- `polyMultiplicitySpace pts d m` is finite-dimensional over $\mathbb{C}$. -/
instance instFiniteDimensionalPolyMultiplicitySpace {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    (d : ℕ) (m : Fin r → ℕ) : FiniteDimensional ℂ (polyMultiplicitySpace pts d m) :=
  Submodule.finiteDimensional_of_le (polyMultiplicitySpace_le_homogeneousSubmodule pts d m)

/-- $\mathrm{GL}_3(\mathbb{C})$-equivariance of `polyMultiplicitySpace`: pushing points forward
by $A \in \mathrm{GL}_3(\mathbb{C})$ corresponds to pulling polynomials back along $A^{-1}$. -/
noncomputable def polyMultiplicitySpaceLinearEquiv {r : ℕ}
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    (d : ℕ) (m : Fin r → ℕ) :
    polyMultiplicitySpace pts d m ≃ₗ[ℂ]
      polyMultiplicitySpace (Projectivization.map A.toLinearMap A.injective ∘ pts) d m where
  toFun F := ⟨MvPolynomial.linearSubst (LinearMap.toMatrix' A.symm.toLinearMap) F.1,
    F.2.1.linearSubst _, fun i ↦ by
      rw [hasProjMultiplicityAtLeast_linearSubst_iff]
      have hmap : Projectivization.map A.symm.toLinearMap A.symm.injective
          (Projectivization.map A.toLinearMap A.injective (pts i)) = pts i := by
        induction pts i using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
      simpa [hmap] using F.2.2 i⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun G := ⟨MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) G.1,
    G.2.1.linearSubst _, fun i ↦
      (hasProjMultiplicityAtLeast_linearSubst_iff A G.1 (pts i) (m i)).mpr (G.2.2 i)⟩
  left_inv F := Subtype.ext (by
    simp [← MvPolynomial.linearSubst_mul_apply, ← LinearMap.toMatrix'_comp, A.symm_comp])
  right_inv G := Subtype.ext (by
    simp [← MvPolynomial.linearSubst_mul_apply, ← LinearMap.toMatrix'_comp, A.comp_symm])

@[simp, grind =] theorem coe_polyMultiplicitySpaceLinearEquiv_apply {r : ℕ}
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    (d : ℕ) (m : Fin r → ℕ) (F : polyMultiplicitySpace pts d m) :
    (polyMultiplicitySpaceLinearEquiv A pts d m F : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.linearSubst (LinearMap.toMatrix' A.symm.toLinearMap) F.1 := by rfl

@[simp, grind =] theorem coe_polyMultiplicitySpaceLinearEquiv_symm_apply {r : ℕ}
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    (d : ℕ) (m : Fin r → ℕ)
    (G : polyMultiplicitySpace (Projectivization.map A.toLinearMap A.injective ∘ pts) d m) :
    ((polyMultiplicitySpaceLinearEquiv A pts d m).symm G : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) G.1 := by rfl

/-- Invariance of `Module.finrank ℂ (polyMultiplicitySpace pts d m)` under
$\mathrm{GL}_3(\mathbb{C})$. -/
theorem finrank_polyMultiplicitySpace_map_linearEquiv {r : ℕ}
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    (d : ℕ) (m : Fin r → ℕ) :
    Module.finrank ℂ
        (polyMultiplicitySpace (Projectivization.map A.toLinearMap A.injective ∘ pts) d m) =
      Module.finrank ℂ (polyMultiplicitySpace pts d m) :=
  (polyMultiplicitySpaceLinearEquiv A pts d m).symm.finrank_eq

/-- Simultaneous permutation of points and multiplicities leaves `polyMultiplicitySpace`
identical as a submodule of $\mathbb{C}[X_0, X_1, X_2]$. -/
@[simp, grind =] theorem polyMultiplicitySpace_comp_perm {r : ℕ} (σ : Equiv.Perm (Fin r))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ) (m : Fin r → ℕ) :
    polyMultiplicitySpace (pts ∘ σ) d (m ∘ σ) = polyMultiplicitySpace pts d m := by
  ext F
  simp only [mem_polyMultiplicitySpace_iff, Function.comp_apply]
  exact and_congr_right' ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Index-permutation linear equivalence on `polyMultiplicitySpace`. -/
noncomputable def polyMultiplicitySpacePermEquiv {r : ℕ} (σ : Equiv.Perm (Fin r))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ) (m : Fin r → ℕ) :
    polyMultiplicitySpace pts d m ≃ₗ[ℂ] polyMultiplicitySpace (pts ∘ σ) d (m ∘ σ) :=
  LinearEquiv.ofEq _ _ (polyMultiplicitySpace_comp_perm σ pts d m).symm

@[simp, grind =] theorem coe_polyMultiplicitySpacePermEquiv_apply {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ) (m : Fin r → ℕ)
    (F : polyMultiplicitySpace pts d m) :
    (polyMultiplicitySpacePermEquiv σ pts d m F : MvPolynomial (Fin 3) ℂ) = F.1 := by rfl

@[simp, grind =] theorem coe_polyMultiplicitySpacePermEquiv_symm_apply {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ) (m : Fin r → ℕ)
    (F : polyMultiplicitySpace (pts ∘ σ) d (m ∘ σ)) :
    ((polyMultiplicitySpacePermEquiv σ pts d m).symm F : MvPolynomial (Fin 3) ℂ) = F.1 := by rfl

/-- Dimension invariance of `polyMultiplicitySpace` under simultaneous index permutation. -/
theorem finrank_polyMultiplicitySpace_comp_perm {r : ℕ} (σ : Equiv.Perm (Fin r))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (d : ℕ) (m : Fin r → ℕ) :
    Module.finrank ℂ (polyMultiplicitySpace (pts ∘ σ) d (m ∘ σ)) =
      Module.finrank ℂ (polyMultiplicitySpace pts d m) :=
  (polyMultiplicitySpacePermEquiv σ pts d m).symm.finrank_eq

private lemma sum_three_eq_of_isHomogeneous {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {s : Fin 3 →₀ ℕ} (hs : s ∈ F.support) :
    s 0 + s 1 + s 2 = d := by
  have hd : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hs)
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd

private lemma hasProjMultiplicityAtLeast_stdThreePoints_zero_iff
    {F : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hF : F.IsHomogeneous d) (m : ℕ) :
    HasProjMultiplicityAtLeast F (stdThreePoints 0) m ↔
      ∀ s ∈ F.support, s 0 + m ≤ d := by
  let A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := LinearEquiv.refl ℂ (Fin 3 → ℂ)
  have he0 : A ![1, 0, 0] ≠ 0 := fun h ↦ by simpa [A] using congrFun h 0
  have hp : Projectivization.mk ℂ (A ![1, 0, 0]) he0 = stdThreePoints 0 := by
    rw [stdThreePoints_def, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext j; fin_cases j <;> simp [A]
  rw [(hasProjMultiplicityAtLeast_iff_affine_or_blowup hF A he0 hp m).1]
  have hmat : LinearMap.toMatrix' A.toLinearMap = 1 := LinearMap.toMatrix'_id
  have hchart : projAffineChartPoly A.toLinearMap F = TauCeti.dehomogenize 0 F := by
    rw [projAffineChartPoly_def, hmat, MvPolynomial.linearSubst_one]; rfl
  rw [hchart]
  refine ⟨fun h s hs ↦ ?_, fun h u hu ↦ ?_⟩
  · have hs_deg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hs)
    let u : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (s ∘ Fin.succAbove 0)
    have hcu := TauCeti.coeff_dehomogenize_of_isHomogeneous hF 0 hs_deg
    have hmu : m ≤ u.degree := by
      by_contra! hlt
      exact MvPolynomial.mem_support_iff.mp hs (hcu ▸ h u hlt)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hmu
    have hs3 := sum_three_eq_of_isHomogeneous hF hs
    simp only [u, Finsupp.equivFunOnFinite_symm_apply_apply, Function.comp_apply,
      Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hmu
    omega
  · conv_lhs => rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [TauCeti.dehomogenize_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hs_deg := sum_three_eq_of_isHomogeneous hF hs
    have hsm := h s hs
    have hu_deg : (Finsupp.equivFunOnFinite.symm (s ∘ Fin.succAbove 0)).degree = s 1 + s 2 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; simp
    rw [← heq, hu_deg] at hu
    omega

/-- Coordinate-vertex multiplicity characterization: for homogeneous $F$ of degree $d$ and
$k \in \mathrm{Fin}\,3$, $F$ has multiplicity at least $m$ at `stdThreePoints k` iff every
monomial $s \in F.\mathrm{support}$ satisfies $s(k) + m \le d$. -/
theorem hasProjMultiplicityAtLeast_stdThreePoints_iff {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (k : Fin 3) (m : ℕ) :
    HasProjMultiplicityAtLeast F (stdThreePoints k) m ↔
      ∀ s ∈ F.support, s k + m ≤ d := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  let A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ σ
  have hmap : Projectivization.map A.toLinearMap A.injective (stdThreePoints 0) =
      stdThreePoints k := by
    rw [stdThreePoints_def, stdThreePoints_def, Projectivization.map_mk,
      Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    rw [one_smul]
    change Pi.single k 1 = A (Pi.single 0 1)
    ext j; fin_cases k <;> fin_cases j <;> simp [A, σ, Equiv.swap_apply_def]
  have hsubst : MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) =
      MvPolynomial.rename σ := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [MvPolynomial.linearSubst_X, MvPolynomial.rename_X,
      Finset.sum_eq_single (σ i) (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · have h1 : LinearMap.toMatrix' A.toLinearMap i (σ i) = 1 := by
        change A (Pi.single (σ i) 1) i = 1; simp [A]
      simp [h1]
    · have h0 : LinearMap.toMatrix' A.toLinearMap i j = 0 := by
        change A (Pi.single j 1) i = 0; simp [A, Pi.single_eq_of_ne hj.symm]
      simp [h0]
  have hG : (MvPolynomial.rename σ F).IsHomogeneous d := by
    rw [← hsubst]; exact hF.linearSubst _
  rw [← hmap, ← hasProjMultiplicityAtLeast_linearSubst_iff, hsubst,
    hasProjMultiplicityAtLeast_stdThreePoints_zero_iff hG]
  have hcoeff : ∀ t : Fin 3 →₀ ℕ,
      (MvPolynomial.rename σ F).coeff t =
        F.coeff (Finsupp.equivFunOnFinite.symm (t ∘ σ)) := fun t ↦ by
    conv_lhs => rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm (t ∘ σ)) (fun s _ hne ↦ ?_)
      (fun hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot])]
    · have hmon : MvPolynomial.rename σ
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (t ∘ σ))
            (F.coeff (Finsupp.equivFunOnFinite.symm (t ∘ σ)))) =
          MvPolynomial.monomial t (F.coeff (Finsupp.equivFunOnFinite.symm (t ∘ σ))) := by
        rw [MvPolynomial.rename_monomial]
        refine congrArg (MvPolynomial.monomial · _) (Finsupp.ext fun j ↦ ?_)
        rw [Finsupp.mapDomain_equiv_apply (f := σ)]
        simp [σ]
      simp [hmon]
    · rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      refine (hne (Finsupp.ext fun j ↦ ?_)).elim
      have hj := Finsupp.ext_iff.mp heq (σ j)
      rw [Finsupp.mapDomain_equiv_apply (f := σ)] at hj
      simpa [σ] using hj
  refine ⟨fun h s hs ↦ ?_, fun h t ht ↦ ?_⟩
  · let t : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (s ∘ σ)
    have ht_back : Finsupp.equivFunOnFinite.symm (t ∘ σ) = s := by
      ext j; simp [t, σ]
    have ht : t ∈ (MvPolynomial.rename σ F).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff t, ht_back]
      exact MvPolynomial.mem_support_iff.mp hs
    have h0 := h t ht
    have ht0 : t 0 = s k := by simp [t, σ]
    rwa [ht0] at h0
  · let s : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (t ∘ σ)
    have hs : s ∈ F.support := by
      rw [MvPolynomial.mem_support_iff]
      exact hcoeff t ▸ MvPolynomial.mem_support_iff.mp ht
    have hsk : s k = t 0 := by simp [s, σ]
    simpa [hsk] using h s hs

/-- Vanishing of coefficients violating the coordinate-vertex multiplicity bound
$s(k) + m \le d$. -/
theorem coeff_eq_zero_of_hasProjMultiplicityAtLeast_stdThreePoints
    {F : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hF : F.IsHomogeneous d) {k : Fin 3} {m : ℕ}
    (hm : HasProjMultiplicityAtLeast F (stdThreePoints k) m) {s : Fin 3 →₀ ℕ}
    (hs : d < s k + m) : F.coeff s = 0 := by
  by_contra hne
  have hle := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF k m).mp hm s
    (MvPolynomial.mem_support_iff.mpr hne)
  omega

end MultiplicitySpace

section CremonaPullbackAndStrictTransform

/-- Quadratic Cremona algebra endomorphism
$\mathrm{Cr}^* : \mathbb{C}[X_0, X_1, X_2] \to \mathbb{C}[X_0, X_1, X_2]$ sending
$(X_0, X_1, X_2) \mapsto (X_1 X_2, X_0 X_2, X_0 X_1)$. -/
noncomputable def cremonaPullback : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 1 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 1]

/-- Definitional unfolding of `cremonaPullback`. -/
theorem cremonaPullback_def :
    cremonaPullback =
      MvPolynomial.aeval
        ![MvPolynomial.X 1 * MvPolynomial.X 2,
          MvPolynomial.X 0 * MvPolynomial.X 2,
          MvPolynomial.X 0 * MvPolynomial.X 1] := by rfl

@[simp, grind =] theorem cremonaPullback_X_zero :
    cremonaPullback (MvPolynomial.X 0) = MvPolynomial.X 1 * MvPolynomial.X 2 := by
  simp [cremonaPullback_def]

@[simp, grind =] theorem cremonaPullback_X_one :
    cremonaPullback (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 2 := by
  simp [cremonaPullback_def]

@[simp, grind =] theorem cremonaPullback_X_two :
    cremonaPullback (MvPolynomial.X 2) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [cremonaPullback_def]

@[simp, grind =] theorem eval_cremonaPullback (x : Fin 3 → ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval x (cremonaPullback F) =
      MvPolynomial.eval ![x 1 * x 2, x 0 * x 2, x 0 * x 1] F := by
  rw [cremonaPullback_def, ← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have hev : (fun i : Fin 3 ↦ MvPolynomial.aeval x
      ((![MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 0 * MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 3) ℂ) i)) =
      ![x 1 * x 2, x 0 * x 2, x 0 * x 1] := by ext i; fin_cases i <;> simp
  rw [hev, MvPolynomial.aeval_eq_eval]

private lemma cremonaPullback_monomial (s : Fin 3 →₀ ℕ) (c : ℂ) :
    cremonaPullback (MvPolynomial.monomial s c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![s 1 + s 2, s 0 + s 2, s 0 + s 1]) c := by
  rw [cremonaPullback_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Finsupp.equivFunOnFinite_symm_apply_apply, mul_pow, pow_add]
  ring

/-- Strict-transform operator $\mathcal{T}_{d, m}(F)$ extracting the polynomial quotient
$X_0^{-m_0} X_1^{-m_1} X_2^{-m_2} F(X_1 X_2, X_0 X_2, X_0 X_1)$ via the filtered monomial sum
over $s \in F.\mathrm{support}$ satisfying $\forall k,\; s(k) + m(k) \le d$. -/
noncomputable def cremonaStrictTransform (d : ℕ) (m : Fin 3 → ℕ)
    (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ s ∈ F.support with ∀ k : Fin 3, s k + m k ≤ d,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k ↦ d - s k - m k) (F.coeff s)

/-- Definitional unfolding of `cremonaStrictTransform`. -/
theorem cremonaStrictTransform_def (d : ℕ) (m : Fin 3 → ℕ) (F : MvPolynomial (Fin 3) ℂ) :
    cremonaStrictTransform d m F =
      ∑ s ∈ F.support with ∀ k : Fin 3, s k + m k ≤ d,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k ↦ d - s k - m k)
          (F.coeff s) := by rfl

@[simp, grind =] theorem cremonaStrictTransform_zero (d : ℕ) (m : Fin 3 → ℕ) :
    cremonaStrictTransform d m 0 = 0 := by
  simp [cremonaStrictTransform_def]

@[simp, grind =] theorem cremonaStrictTransform_add (d : ℕ) (m : Fin 3 → ℕ)
    (F G : MvPolynomial (Fin 3) ℂ) :
    cremonaStrictTransform d m (F + G) =
      cremonaStrictTransform d m F + cremonaStrictTransform d m G := by
  classical
  let U := (F.support ∪ G.support).filter fun s : Fin 3 →₀ ℕ ↦ ∀ k : Fin 3, s k + m k ≤ d
  have hsub : ∀ H : MvPolynomial (Fin 3) ℂ, H.support ⊆ F.support ∪ G.support →
      cremonaStrictTransform d m H =
        ∑ s ∈ U, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun k ↦ d - s k - m k) (H.coeff s) := fun H hH ↦ by
    rw [cremonaStrictTransform_def]
    refine Finset.sum_subset (Finset.filter_subset_filter _ hH) fun s hsU hsH ↦ ?_
    have hnot : s ∉ H.support := fun hmem ↦
      hsH (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hsU).2⟩)
    rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]
  rw [hsub (F + G) MvPolynomial.support_add, hsub F Finset.subset_union_left,
    hsub G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

@[simp, grind =] theorem cremonaStrictTransform_smul (d : ℕ) (m : Fin 3 → ℕ)
    (c : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    cremonaStrictTransform d m (c • F) = c • cremonaStrictTransform d m F := by
  classical
  let U := F.support.filter fun s : Fin 3 →₀ ℕ ↦ ∀ k : Fin 3, s k + m k ≤ d
  have h1 : cremonaStrictTransform d m (c • F) =
      ∑ s ∈ U, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun k ↦ d - s k - m k) ((c • F).coeff s) := by
    rw [cremonaStrictTransform_def]
    refine Finset.sum_subset (Finset.filter_subset_filter _ MvPolynomial.support_smul)
      fun s hsU hsH ↦ ?_
    have hnot : s ∉ (c • F).support := fun hmem ↦
      hsH (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hsU).2⟩)
    rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]
  rw [h1, cremonaStrictTransform_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [MvPolynomial.smul_monomial]

/-- Bundled $\mathbb{C}$-linear strict-transform operator $\mathcal{T}_{d, m}$. -/
noncomputable def cremonaStrictTransformLinearMap (d : ℕ) (m : Fin 3 → ℕ) :
    MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ where
  toFun := cremonaStrictTransform d m
  map_add' := cremonaStrictTransform_add d m
  map_smul' := cremonaStrictTransform_smul d m

@[simp, grind =] theorem cremonaStrictTransformLinearMap_apply (d : ℕ) (m : Fin 3 → ℕ)
    (F : MvPolynomial (Fin 3) ℂ) :
    cremonaStrictTransformLinearMap d m F = cremonaStrictTransform d m F := by rfl

private lemma filter_support_eq_of_vertex_mult {d : ℕ} {m : Fin 3 → ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k)) :
    (F.support.filter fun s : Fin 3 →₀ ℕ ↦ ∀ k : Fin 3, s k + m k ≤ d) = F.support :=
  Finset.filter_eq_self.mpr fun s hs k ↦
    (hasProjMultiplicityAtLeast_stdThreePoints_iff hF k (m k)).mp (hm k) s hs

/-- Monomial factorization of quadratic Cremona pullback: for homogeneous $F$ of degree $d$ with
multiplicity $\ge m_k$ at `stdThreePoints k` ($k = 0, 1, 2$),
$X_0^{m_0} X_1^{m_1} X_2^{m_2} \cdot \mathcal{T}_{d, m}(F) = \mathrm{Cr}^* F$. -/
theorem monomial_mul_cremonaStrictTransform {d : ℕ} {m : Fin 3 → ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k)) :
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 *
      cremonaStrictTransform d m F = cremonaPullback F := by
  rw [cremonaStrictTransform_def, filter_support_eq_of_vertex_mult hF hm, Finset.mul_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, one_mul, cremonaPullback_monomial]
  have hs_deg := sum_three_eq_of_isHomogeneous hF hs
  have h0 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF 0 (m 0)).mp (hm 0) s hs
  have h1 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF 1 (m 1)).mp (hm 1) s hs
  have h2 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF 2 (m 2)).mp (hm 2) s hs
  refine congrArg (MvPolynomial.monomial · (F.coeff s)) (Finsupp.ext fun k ↦ ?_)
  fin_cases k <;> simp <;> omega

/-- Homogeneity of $\mathcal{T}_{d, m}(F)$ of degree $2 d - (m_0 + m_1 + m_2)$ when $F$ is
homogeneous of degree $d$ and satisfies the vertex multiplicity bounds. -/
theorem isHomogeneous_cremonaStrictTransform {d : ℕ} {m : Fin 3 → ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k))
    (hle : m 0 + m 1 + m 2 ≤ 2 * d) :
    (cremonaStrictTransform d m F).IsHomogeneous (2 * d - (m 0 + m 1 + m 2)) := by
  rw [cremonaStrictTransform_def, filter_support_eq_of_vertex_mult hF hm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  refine MvPolynomial.isHomogeneous_monomial (F.coeff s) ?_
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have hs_deg := sum_three_eq_of_isHomogeneous hF hs
  have h0 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF 0 (m 0)).mp (hm 0) s hs
  have h1 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF 1 (m 1)).mp (hm 1) s hs
  have h2 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF 2 (m 2)).mp (hm 2) s hs
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

/-- Coordinate-vertex multiplicity of the strict transform $\mathcal{T}_{d, m}(F)$: if
$d' + (m_0 + m_1 + m_2) = 2 d$ and $m'_k + (m_0 + m_1 + m_2) = d + m_k$, then
$\mathcal{T}_{d, m}(F)$ has multiplicity at least $m'_k$ at `stdThreePoints k`. -/
theorem hasProjMultiplicityAtLeast_cremonaStrictTransform_vertex {d d' : ℕ} {m : Fin 3 → ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ j : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints j) (m j))
    (hd' : d' + (m 0 + m 1 + m 2) = 2 * d) (k : Fin 3) {mk' : ℕ}
    (hmk' : mk' + (m 0 + m 1 + m 2) = d + m k) :
    HasProjMultiplicityAtLeast (cremonaStrictTransform d m F) (stdThreePoints k) mk' := by
  have hG_hom : (cremonaStrictTransform d m F).IsHomogeneous d' := by
    have hsub : 2 * d - (m 0 + m 1 + m 2) = d' := by omega
    exact hsub ▸ isHomogeneous_cremonaStrictTransform hF hm (by omega)
  rw [hasProjMultiplicityAtLeast_stdThreePoints_iff hG_hom k mk']
  intro t ht
  rw [cremonaStrictTransform_def, filter_support_eq_of_vertex_mult hF hm] at ht
  obtain ⟨s, hs, ht_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)
  have ht_eq : t = Finsupp.equivFunOnFinite.symm fun j ↦ d - s j - m j :=
    MvPolynomial.support_monomial_subset ht_mem |> Finset.mem_singleton.mp
  have hsk := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF k (m k)).mp (hm k) s hs
  subst ht_eq
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

private lemma cremonaPullback_cremonaPullback {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous d) :
    cremonaPullback (cremonaPullback F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ d) 1 * F := by
  conv_lhs => rw [F.as_sum, map_sum, map_sum]
  conv_rhs => rw [F.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [cremonaPullback_monomial, cremonaPullback_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul]
  have hs_deg := sum_three_eq_of_isHomogeneous hF hs
  refine congrArg (MvPolynomial.monomial · (F.coeff s)) (Finsupp.ext fun k ↦ ?_)
  fin_cases k <;> simp <;> omega

/-- Involutivity $\mathcal{T}_{d', m'}(\mathcal{T}_{d, m}(F)) = F$ on homogeneous forms satisfying
the vertex multiplicity bounds under $s_{0, 1, 2}$-transformed parameters $(d', m')$. -/
theorem cremonaStrictTransform_cremonaStrictTransform {d d' : ℕ} {m m' : Fin 3 → ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k))
    (hd' : d' + (m 0 + m 1 + m 2) = 2 * d)
    (hm' : ∀ k : Fin 3, m' k + (m 0 + m 1 + m 2) = d + m k) :
    cremonaStrictTransform d' m' (cremonaStrictTransform d m F) = F := by
  let G := cremonaStrictTransform d m F
  have hG_hom : G.IsHomogeneous d' := by
    have hsub : 2 * d - (m 0 + m 1 + m 2) = d' := by omega
    exact hsub ▸ isHomogeneous_cremonaStrictTransform hF hm (by omega)
  have hG_mult : ∀ k : Fin 3, HasProjMultiplicityAtLeast G (stdThreePoints k) (m' k) :=
    fun k ↦ hasProjMultiplicityAtLeast_cremonaStrictTransform_vertex hF hm hd' k (hm' k)
  let Md : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ d) 1
  have hMd_ne : Md ≠ 0 := by simp [Md]
  have hmon_prod :
      cremonaPullback (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m') 1 = Md := by
    rw [cremonaPullback_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have h0 := hm' 0; have h1 := hm' 1; have h2 := hm' 2
    exact congrArg (MvPolynomial.monomial · 1)
      (Finsupp.ext fun k ↦ by fin_cases k <;> simp <;> omega)
  refine mul_left_cancel₀ hMd_ne ?_
  calc Md * cremonaStrictTransform d' m' G
      = cremonaPullback (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1) *
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m') 1 *
            cremonaStrictTransform d' m' G) := by rw [← mul_assoc, hmon_prod]
    _ = cremonaPullback (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1) *
          cremonaPullback G := by rw [monomial_mul_cremonaStrictTransform hG_hom hG_mult]
    _ = cremonaPullback (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 * G) := by
          rw [map_mul]
    _ = cremonaPullback (cremonaPullback F) := by
          rw [monomial_mul_cremonaStrictTransform hF hm]
    _ = Md * F := cremonaPullback_cremonaPullback hF

end CremonaPullbackAndStrictTransform

section CoordTorusAndLinearIso

/-- Membership in the open coordinate torus
$U_{\mathrm{tor}} = \{[x_0 : x_1 : x_2] \in \mathbb{P}^2(\mathbb{C}) : x_0 x_1 x_2 \ne 0\}$. -/
def IsInCoordTorus (p : ℙ ℂ (Fin 3 → ℂ)) : Prop :=
  ∀ k : Fin 3, p.rep k ≠ 0

/-- Definitional unfolding of `IsInCoordTorus`. -/
theorem isInCoordTorus_def (p : ℙ ℂ (Fin 3 → ℂ)) :
    IsInCoordTorus p = (∀ k : Fin 3, p.rep k ≠ 0) := by rfl

@[simp, grind =] theorem isInCoordTorus_mk_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    IsInCoordTorus (Projectivization.mk ℂ v hv) ↔ ∀ k : Fin 3, v k ≠ 0 := by
  rw [isInCoordTorus_def]
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ v _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℂ v hv))
  refine forall_congr' fun k ↦ ?_
  have huk : (Projectivization.mk ℂ v hv).rep k = (u : ℂ) * v k := by
    simpa [Units.smul_def] using (congrFun hu k).symm
  rw [huk, mul_ne_zero_iff]
  exact and_iff_right u.ne_zero

/-- None of the three coordinate vertices lies in the coordinate torus. -/
@[simp] theorem not_isInCoordTorus_stdThreePoints (k : Fin 3) :
    ¬ IsInCoordTorus (stdThreePoints k) := by
  rw [stdThreePoints_def, isInCoordTorus_mk_iff]
  push Not
  fin_cases k
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

/-- Standard quadratic Cremona map $\mathrm{Cr} : \mathbb{P}^2(\mathbb{C}) \to
\mathbb{P}^2(\mathbb{C})$, sending $[x_0 : x_1 : x_2] \mapsto [x_1 x_2 : x_0 x_2 : x_0 x_1]$
wherever the latter is nonzero and fixing points where $x_1 x_2 = x_0 x_2 = x_0 x_1 = 0$. -/
noncomputable def cremonaPoint (p : ℙ ℂ (Fin 3 → ℂ)) : ℙ ℂ (Fin 3 → ℂ) :=
  let w : Fin 3 → ℂ := ![p.rep 1 * p.rep 2, p.rep 0 * p.rep 2, p.rep 0 * p.rep 1]
  if hw : w ≠ 0 then Projectivization.mk ℂ w hw else p

/-- Definitional unfolding of `cremonaPoint`. -/
theorem cremonaPoint_def (p : ℙ ℂ (Fin 3 → ℂ)) :
    cremonaPoint p =
      let w : Fin 3 → ℂ := ![p.rep 1 * p.rep 2, p.rep 0 * p.rep 2, p.rep 0 * p.rep 1]
      if hw : w ≠ 0 then Projectivization.mk ℂ w hw else p := by rfl

/-- On `[v]` with `![v 1 * v 2, v 0 * v 2, v 0 * v 1] ≠ 0`, `cremonaPoint` evaluates to
`[v 1 * v 2 : v 0 * v 2 : v 0 * v 1]`. -/
@[simp, grind =] theorem cremonaPoint_mk_of_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hw : (![v 1 * v 2, v 0 * v 2, v 0 * v 1] : Fin 3 → ℂ) ≠ 0) :
    cremonaPoint (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ ![v 1 * v 2, v 0 * v 2, v 0 * v 1] hw := by
  rw [cremonaPoint_def]
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ v _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℂ v hv))
  have hrep : (Projectivization.mk ℂ v hv).rep = (u : ℂ) • v := hu.symm
  have hw_eq : (![(Projectivization.mk ℂ v hv).rep 1 * (Projectivization.mk ℂ v hv).rep 2,
      (Projectivization.mk ℂ v hv).rep 0 * (Projectivization.mk ℂ v hv).rep 2,
      (Projectivization.mk ℂ v hv).rep 0 * (Projectivization.mk ℂ v hv).rep 1] : Fin 3 → ℂ) =
      ((u ^ 2 : ℂˣ) : ℂ) • ![v 1 * v 2, v 0 * v 2, v 0 * v 1] := by
    ext k; fin_cases k <;> simp [hrep, Units.val_pow_eq_pow_val] <;> ring
  have hw' : (![(Projectivization.mk ℂ v hv).rep 1 * (Projectivization.mk ℂ v hv).rep 2,
      (Projectivization.mk ℂ v hv).rep 0 * (Projectivization.mk ℂ v hv).rep 2,
      (Projectivization.mk ℂ v hv).rep 0 * (Projectivization.mk ℂ v hv).rep 1] :
        Fin 3 → ℂ) ≠ 0 := by
    rw [hw_eq]; exact smul_ne_zero (u ^ 2).ne_zero hw
  dsimp only
  split_ifs with hw_cond
  · rw [Projectivization.mk_eq_mk_iff]
    exact ⟨u ^ 2, hw_eq.symm⟩
  · exact (hw_cond hw').elim

/-- `cremonaPoint` fixes the three coordinate vertices `stdThreePoints`. -/
@[simp, grind =] theorem cremonaPoint_stdThreePoints (k : Fin 3) :
    cremonaPoint (stdThreePoints k) = stdThreePoints k := by
  rw [cremonaPoint_def]
  have hmk : Projectivization.mk ℂ (stdThreePoints k).rep (stdThreePoints k).rep_ne_zero =
      Projectivization.mk ℂ (Pi.single k 1) (single_one_ne_zero_fin_three k) := by
    rw [Projectivization.mk_rep, stdThreePoints_def]
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  have hrep : ∀ j : Fin 3,
      (stdThreePoints k).rep j = (u : ℂ) * (Pi.single k 1 : Fin 3 → ℂ) j := fun j ↦ by
    simpa [Units.smul_def] using (congrFun hu j).symm
  have hw0 : (![(stdThreePoints k).rep 1 * (stdThreePoints k).rep 2,
      (stdThreePoints k).rep 0 * (stdThreePoints k).rep 2,
      (stdThreePoints k).rep 0 * (stdThreePoints k).rep 1] : Fin 3 → ℂ) = 0 := by
    ext j; simp only [hrep]; fin_cases k <;> fin_cases j <;> simp
  dsimp only
  split_ifs with hw_cond
  · exact (hw_cond hw0).elim
  · rfl

/-- `cremonaPoint` preserves the coordinate torus `IsInCoordTorus`. -/
theorem IsInCoordTorus.cremonaPoint {p : ℙ ℂ (Fin 3 → ℂ)} (hp : IsInCoordTorus p) :
    IsInCoordTorus (AlgebraicGeometry.cremonaPoint p) := by
  have hw : (![p.rep 1 * p.rep 2, p.rep 0 * p.rep 2, p.rep 0 * p.rep 1] : Fin 3 → ℂ) ≠ 0 :=
    fun h ↦ mul_ne_zero (hp 1) (hp 2) (by simpa using congrFun h 0)
  rw [cremonaPoint_def]
  dsimp only
  split_ifs with hw_cond
  · rw [isInCoordTorus_mk_iff]
    intro k; fin_cases k <;> exact mul_ne_zero (hp _) (hp _)
  · exact (hw_cond hw).elim

/-- On the open coordinate torus, `cremonaPoint` is an involution. -/
@[simp, grind =] theorem cremonaPoint_cremonaPoint_of_isInCoordTorus {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : IsInCoordTorus p) : cremonaPoint (cremonaPoint p) = p := by
  let w : Fin 3 → ℂ := ![p.rep 1 * p.rep 2, p.rep 0 * p.rep 2, p.rep 0 * p.rep 1]
  have hw : w ≠ 0 := fun h ↦ mul_ne_zero (hp 1) (hp 2) (by simpa [w] using congrFun h 0)
  have hw2 : (![w 1 * w 2, w 0 * w 2, w 0 * w 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦
    mul_ne_zero (mul_ne_zero (hp 0) (hp 2)) (mul_ne_zero (hp 0) (hp 1))
      (by simpa [w] using congrFun h 0)
  have hc0 : p.rep 0 * p.rep 1 * p.rep 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)
  have h1 : cremonaPoint p = Projectivization.mk ℂ w hw := by simp [cremonaPoint_def, w, hw]
  rw [h1, cremonaPoint_mk_of_ne_zero hw hw2, ← p.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.rep 0 * p.rep 1 * p.rep 2) hc0, ?_⟩
  ext k; fin_cases k <;> simp [w, Units.smul_def] <;> ring

/-- For any torus point $p$, `cremonaPoint p` avoids all three coordinate vertices. -/
theorem cremonaPoint_ne_stdThreePoints {p : ℙ ℂ (Fin 3 → ℂ)} (hp : IsInCoordTorus p)
    (k : Fin 3) : cremonaPoint p ≠ stdThreePoints k :=
  fun heq ↦ not_isInCoordTorus_stdThreePoints k (heq ▸ hp.cremonaPoint)

private lemma le_orderAt_iff_forall_foldr_pderiv {F : MvPolynomial (Fin 3) ℂ}
    {v : Fin 3 → ℂ} {m : ℕ} :
    (m : ℕ∞) ≤ F.orderAt v ↔
      ∀ l : List (Fin 3), l.length < m →
        MvPolynomial.eval v (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
  have hrev : ∀ l : List (Fin 3), l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F =
      l.reverse.foldl (fun q i ↦ MvPolynomial.pderiv i q) F := fun l ↦ by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih]
  rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
  refine ⟨fun h l hl ↦ hrev l ▸ h l.reverse (by simpa using hl), fun h l hl ↦ ?_⟩
  have := h l.reverse (by simpa using hl)
  rwa [hrev, List.reverse_reverse] at this

/-- Multiplicity preservation equivalence for $\mathcal{T}_{d, m}(F)$ at any point $p$ in the
open coordinate torus $U_{\mathrm{tor}}$. -/
theorem hasProjMultiplicityAtLeast_cremonaStrictTransform_iff_of_isInCoordTorus
    {d : ℕ} {m : Fin 3 → ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k))
    (hle : m 0 + m 1 + m 2 ≤ 2 * d) {p : ℙ ℂ (Fin 3 → ℂ)} (hp : IsInCoordTorus p) (q : ℕ) :
    HasProjMultiplicityAtLeast (cremonaStrictTransform d m F) (cremonaPoint p) q ↔
      HasProjMultiplicityAtLeast F p q := by
  let G := cremonaStrictTransform d m F
  let Mm : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1
  let x := p.rep
  let y : Fin 3 → ℂ := ![x 1 * x 2, x 0 * x 2, x 0 * x 1]
  have hy : y ≠ 0 := fun h ↦ mul_ne_zero (hp 1) (hp 2) (by simpa [y, x] using congrFun h 0)
  have hcr : cremonaPoint p = Projectivization.mk ℂ y hy := by simp [cremonaPoint_def, y, x, hy]
  have hG : G.IsHomogeneous (2 * d - (m 0 + m 1 + m 2)) :=
    isHomogeneous_cremonaStrictTransform hF hm hle
  let g : Fin 3 → MvPolynomial (Fin 3) ℂ :=
    ![MvPolynomial.X 1 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 1]
  have hm_ord : Mm.orderAt y = 0 := by
    rw [MvPolynomial.orderAt_eq_zero_iff, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    have hy0 : y 0 ≠ 0 := mul_ne_zero (hp 1) (hp 2)
    have hy1 : y 1 ≠ 0 := mul_ne_zero (hp 0) (hp 2)
    have hy2 : y 2 ≠ 0 := mul_ne_zero (hp 0) (hp 1)
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ hy1)) (pow_ne_zero _ hy2)
  constructor
  · intro hq
    rw [hcr, hasProjMultiplicityAtLeast_mk_iff_of_isHomogeneous hG,
      ← le_orderAt_iff_forall_foldr_pderiv] at hq
    have hev_g : (fun i : Fin 3 ↦ MvPolynomial.eval x (g i)) = y := by
      ext k; fin_cases k <;> simp [g, y]
    have hpull := MvPolynomial.orderAt_le_orderAt_aeval g x G
    rw [hev_g, ← cremonaPullback_def] at hpull
    have hmul : cremonaPullback Mm * cremonaPullback G =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ d) 1 * F := by
      rw [← map_mul, monomial_mul_cremonaStrictTransform hF hm, cremonaPullback_cremonaPullback hF]
    have hord_mul := congrArg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.orderAt x) hmul
    rw [MvPolynomial.orderAt_mul, MvPolynomial.orderAt_mul] at hord_mul
    have hpull_m_ord : (cremonaPullback Mm).orderAt x = 0 := by
      rw [MvPolynomial.orderAt_eq_zero_iff, eval_cremonaPullback]
      exact MvPolynomial.orderAt_eq_zero_iff.mp hm_ord
    have hd_ord :
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ d) (1 : ℂ)).orderAt x =
          0 := by
      rw [MvPolynomial.orderAt_eq_zero_iff, MvPolynomial.eval_monomial, one_mul,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hp 0)) (pow_ne_zero _ (hp 1)))
        (pow_ne_zero _ (hp 2))
    rw [hpull_m_ord, zero_add, hd_ord, zero_add] at hord_mul
    rw [hasProjMultiplicityAtLeast_iff_eval_rep hF p q, ← le_orderAt_iff_forall_foldr_pderiv]
    exact hq.trans (hpull.trans hord_mul.le)
  · intro hq
    have hc0 : x 0 * x 1 * x 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)
    let c : ℂˣ := Units.mk0 (x 0 * x 1 * x 2) hc0
    have hord_cx : (q : ℕ∞) ≤ F.orderAt (c • x) := by
      rw [← p.mk_rep, hasProjMultiplicityAtLeast_mk_iff] at hq
      exact le_orderAt_iff_forall_foldr_pderiv.mpr (hq c)
    have hev_g : (fun i : Fin 3 ↦ MvPolynomial.eval y (g i)) = c • x := by
      ext k; fin_cases k <;> simp [g, y, c, Units.smul_def] <;> ring
    have hpull := MvPolynomial.orderAt_le_orderAt_aeval g y F
    rw [hev_g, ← cremonaPullback_def, ← monomial_mul_cremonaStrictTransform hF hm,
      MvPolynomial.orderAt_mul, hm_ord, zero_add] at hpull
    rw [hcr, hasProjMultiplicityAtLeast_mk_iff_of_isHomogeneous hG,
      ← le_orderAt_iff_forall_foldr_pderiv]
    exact hord_cx.trans hpull

/-- Multiplicity preservation of $\mathcal{T}_{d, m}(F)$ at any point $p$ in the open coordinate
torus $U_{\mathrm{tor}}$. -/
theorem hasProjMultiplicityAtLeast_cremonaStrictTransform_of_isInCoordTorus
    {d : ℕ} {m : Fin 3 → ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k))
    (hle : m 0 + m 1 + m 2 ≤ 2 * d) {p : ℙ ℂ (Fin 3 → ℂ)} (hp : IsInCoordTorus p)
    {q : ℕ} (hq : HasProjMultiplicityAtLeast F p q) :
    HasProjMultiplicityAtLeast (cremonaStrictTransform d m F) (cremonaPoint p) q :=
  (hasProjMultiplicityAtLeast_cremonaStrictTransform_iff_of_isInCoordTorus hF hm hle hp q).mpr hq

/-- Standard Cremona point-configuration transform fixing indices $i < 3$ and applying
`cremonaPoint` to indices $j \ge 3$. -/
noncomputable def stdCremonaPoints {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (i : Fin r) :
    ℙ ℂ (Fin 3 → ℂ) :=
  if i.1 < 3 then pts i else cremonaPoint (pts i)

/-- Definitional unfolding of `stdCremonaPoints`. -/
theorem stdCremonaPoints_def {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (i : Fin r) :
    stdCremonaPoints pts i = if i.1 < 3 then pts i else cremonaPoint (pts i) := by rfl

@[simp, grind =] theorem stdCremonaPoints_of_lt {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    {i : Fin r} (hi : i.1 < 3) : stdCremonaPoints pts i = pts i :=
  ite_eq_left hi

@[simp, grind =] theorem stdCremonaPoints_of_ge {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ))
    {i : Fin r} (hi : 3 ≤ i.1) : stdCremonaPoints pts i = cremonaPoint (pts i) :=
  ite_eq_right (not_lt.mpr hi)

/-- `stdCremonaPoints` is involutive when all points of index $\ge 3$ lie in the coordinate
torus. -/
theorem stdCremonaPoints_stdCremonaPoints {r : ℕ} {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) :
    stdCremonaPoints (stdCremonaPoints pts) = pts := by
  ext i
  by_cases hi : i.1 < 3
  · simp [hi]
  · have hge : 3 ≤ i.1 := not_lt.mp hi
    simp [hge, cremonaPoint_cremonaPoint_of_isInCoordTorus (htor i hge)]

private lemma cremona_param_eq_of_delPezzoCremonaEquiv {r : ℕ} (hr3 : 3 ≤ r)
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ))) :
    d' + (m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩) = 2 * d ∧
      (∀ k : Fin 3,
        m' ⟨k.1, by omega⟩ + (m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩) =
          d + m ⟨k.1, by omega⟩) ∧
      (∀ j : Fin r, 3 ≤ j.1 → m' j = m j) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let i₂ : Fin r := ⟨2, by omega⟩
  have hroot_lin : cremonaRoot r i₀ i₁ i₂ =
      delPezzoHyperplane r - delPezzoExceptional r i₀ -
        delPezzoExceptional r i₁ - delPezzoExceptional r i₂ := by
    ext
    · simp
    · rename_i x; simp [cremonaRoot_snd, sub_eq_add_neg, add_assoc]
  have hE : ∀ x : Fin r, delPezzoForm r ((d : ℤ), fun i ↦ -(m i : ℤ))
      (delPezzoExceptional r x) = (m x : ℤ) := fun x ↦ by
    rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
      Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
        (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
    simp
  have hform : delPezzoForm r ((d : ℤ), fun i ↦ -(m i : ℤ)) (cremonaRoot r i₀ i₁ i₂) =
      (d : ℤ) - m i₀ - m i₁ - m i₂ := by
    rw [hroot_lin, map_sub, map_sub, map_sub, hE, hE, hE]
    simp [delPezzoForm_apply]
  have h1 := congrArg Prod.fst hrefl
  simp only [delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform, Prod.fst_add,
    Prod.smul_fst, cremonaRoot_fst, smul_eq_mul, mul_one, i₀, i₁, i₂] at h1
  refine ⟨by omega, fun k ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases k
    · have hk := congr_fun (congrArg Prod.snd hrefl) i₀
      simp [delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform, cremonaRoot_snd,
        Fin.ext_iff, i₀, i₁, i₂] at hk ⊢
      omega
    · have hk := congr_fun (congrArg Prod.snd hrefl) i₁
      simp [delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform, cremonaRoot_snd,
        Fin.ext_iff, i₀, i₁, i₂] at hk ⊢
      omega
    · have hk := congr_fun (congrArg Prod.snd hrefl) i₂
      simp [delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform, cremonaRoot_snd,
        Fin.ext_iff, i₀, i₁, i₂] at hk ⊢
      omega
  · have hj_eq := congr_fun (congrArg Prod.snd hrefl) j
    have hj0 : j ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
    have hj1 : j ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    have hj2 : j ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₂] at this; omega
    simp only [delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform, Prod.snd_add,
      Prod.smul_snd, cremonaRoot_snd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2,
      i₀, i₁, i₂] at hj_eq
    omega

/-- Linear isomorphism $\mathcal{T}_{d, m} : V_p(d, m) \xrightarrow{\sim} V_{p'}(d', m')$ under the
standard Cremona reflection $s_{0, 1, 2}(d, -m) = (d', -m')$ when $p_0, p_1, p_2$ are the
standard coordinate vertices and $p_j \in U_{\mathrm{tor}}$ for $j \ge 3$. -/
noncomputable def stdCremonaPolyEquiv {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ))) :
    polyMultiplicitySpace pts d m ≃ₗ[ℂ]
      polyMultiplicitySpace (stdCremonaPoints pts) d' m' := by
  let m₀ : Fin 3 → ℕ := fun k ↦ m ⟨k.1, by omega⟩
  let m₀' : Fin 3 → ℕ := fun k ↦ m' ⟨k.1, by omega⟩
  obtain ⟨hd', hm', hj_eq⟩ := cremona_param_eq_of_delPezzoCremonaEquiv hr3 hrefl
  have hrefl_symm :
      delPezzoCremonaEquiv r hr3 ((d' : ℤ), fun i ↦ -(m' i : ℤ)) =
        ((d : ℤ), fun i ↦ -(m i : ℤ)) := by
    rw [← hrefl]
    exact cremonaReflection_involutive
      (show (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])
      (show (⟨0, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ by simp [Fin.ext_iff])
      (show (⟨1, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ by simp [Fin.ext_iff]) _
  obtain ⟨hd_rev, hm_rev, hj_rev⟩ := cremona_param_eq_of_delPezzoCremonaEquiv hr3 hrefl_symm
  have hm₀_sum : m₀ 0 + m₀ 1 + m₀ 2 =
      m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ := rfl
  have hm₀'_sum : m₀' 0 + m₀' 1 + m₀' 2 =
      m' ⟨0, by omega⟩ + m' ⟨1, by omega⟩ + m' ⟨2, by omega⟩ := rfl
  have hstd' : ∀ k : Fin 3, (stdCremonaPoints pts) ⟨k.1, by omega⟩ = stdThreePoints k :=
    fun k ↦ by rw [stdCremonaPoints_of_lt pts k.isLt, hstd k]
  refine
    { toFun := fun F ↦ ⟨cremonaStrictTransform d m₀ F.1, ?_, fun i ↦ ?_⟩
      map_add' := fun F G ↦ Subtype.ext (cremonaStrictTransform_add d m₀ F.1 G.1)
      map_smul' := fun c F ↦ Subtype.ext (cremonaStrictTransform_smul d m₀ c F.1)
      invFun := fun G ↦ ⟨cremonaStrictTransform d' m₀' G.1, ?_, fun i ↦ ?_⟩
      left_inv := fun F ↦ Subtype.ext (cremonaStrictTransform_cremonaStrictTransform F.2.1
        (fun k ↦ hstd k ▸ F.2.2 ⟨k.1, by omega⟩) (hm₀_sum ▸ hd') (fun k ↦ hm' k))
      right_inv := fun G ↦ Subtype.ext (cremonaStrictTransform_cremonaStrictTransform G.2.1
        (fun k ↦ hstd' k ▸ G.2.2 ⟨k.1, by omega⟩) (hm₀'_sum ▸ hd_rev) (fun k ↦ hm_rev k)) }
  · exact (show 2 * d - (m₀ 0 + m₀ 1 + m₀ 2) = d' by omega) ▸
      isHomogeneous_cremonaStrictTransform F.2.1 (fun k ↦ hstd k ▸ F.2.2 ⟨k.1, by omega⟩)
        (by omega)
  · by_cases hi : i.1 < 3
    · rw [stdCremonaPoints_of_lt pts hi, show i = ⟨(⟨i.1, hi⟩ : Fin 3).1, by omega⟩ from rfl,
        hstd ⟨i.1, hi⟩]
      exact hasProjMultiplicityAtLeast_cremonaStrictTransform_vertex F.2.1
        (fun k ↦ hstd k ▸ F.2.2 ⟨k.1, by omega⟩) (hm₀_sum ▸ hd') ⟨i.1, hi⟩ (hm' ⟨i.1, hi⟩)
    · have hge : 3 ≤ i.1 := not_lt.mp hi
      rw [stdCremonaPoints_of_ge pts hge, hj_eq i hge]
      exact hasProjMultiplicityAtLeast_cremonaStrictTransform_of_isInCoordTorus F.2.1
        (fun k ↦ hstd k ▸ F.2.2 ⟨k.1, by omega⟩) (by omega) (htor i hge) (F.2.2 i)
  · exact (show 2 * d' - (m₀' 0 + m₀' 1 + m₀' 2) = d by omega) ▸
      isHomogeneous_cremonaStrictTransform G.2.1 (fun k ↦ hstd' k ▸ G.2.2 ⟨k.1, by omega⟩)
        (by omega)
  · by_cases hi : i.1 < 3
    · rw [show i = ⟨(⟨i.1, hi⟩ : Fin 3).1, by omega⟩ from rfl, hstd ⟨i.1, hi⟩]
      exact hasProjMultiplicityAtLeast_cremonaStrictTransform_vertex G.2.1
        (fun k ↦ hstd' k ▸ G.2.2 ⟨k.1, by omega⟩) (hm₀'_sum ▸ hd_rev) ⟨i.1, hi⟩
        (hm_rev ⟨i.1, hi⟩)
    · have hge : 3 ≤ i.1 := not_lt.mp hi
      have htor' : IsInCoordTorus (stdCremonaPoints pts i) := by
        rw [stdCremonaPoints_of_ge pts hge]; exact (htor i hge).cremonaPoint
      have hinv : cremonaPoint (stdCremonaPoints pts i) = pts i := by
        rw [stdCremonaPoints_of_ge pts hge]
        exact cremonaPoint_cremonaPoint_of_isInCoordTorus (htor i hge)
      rw [← hinv, hj_rev i hge]
      exact hasProjMultiplicityAtLeast_cremonaStrictTransform_of_isInCoordTorus G.2.1
        (fun k ↦ hstd' k ▸ G.2.2 ⟨k.1, by omega⟩) (by omega) htor' (G.2.2 i)

@[simp, grind =] theorem coe_stdCremonaPolyEquiv_apply {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ)))
    (F : polyMultiplicitySpace pts d m) :
    (stdCremonaPolyEquiv hr3 hstd htor hrefl F : MvPolynomial (Fin 3) ℂ) =
      cremonaStrictTransform d (fun k ↦ m ⟨k.1, by omega⟩) F.1 := by rfl

@[simp, grind =] theorem coe_stdCremonaPolyEquiv_symm_apply {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ)))
    (G : polyMultiplicitySpace (stdCremonaPoints pts) d' m') :
    ((stdCremonaPolyEquiv hr3 hstd htor hrefl).symm G : MvPolynomial (Fin 3) ℂ) =
      cremonaStrictTransform d' (fun k ↦ m' ⟨k.1, by omega⟩) G.1 := by rfl

/-- Equality of dimensions $\dim_{\mathbb{C}} V_p(d, m) = \dim_{\mathbb{C}} V_{p'}(d', m')$ under
the standard Cremona reflection $s_{0, 1, 2}(d, -m) = (d', -m')$. -/
theorem finrank_polyMultiplicitySpace_stdCremonaPoints {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ))) :
    Module.finrank ℂ (polyMultiplicitySpace pts d m) =
      Module.finrank ℂ (polyMultiplicitySpace (stdCremonaPoints pts) d' m') :=
  (stdCremonaPolyEquiv hr3 hstd htor hrefl).finrank_eq

end CoordTorusAndLinearIso

end AlgebraicGeometry
