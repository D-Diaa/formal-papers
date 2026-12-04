module

public import PaperLib.Geometry.Complex.Analytic.AnalyticSet
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Analytic.SingularDirection

/-!
# Affine Cones over Complex Projective Analytic Sets and Homogeneous Taylor Ideals

For a subset `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)`, the *punctured affine cone*
`ComplexAnalytic.puncturedAffineCone X` in `ComplexAnalytic.puncturedSpace (n + 1)` consists of all
nonzero vectors `v : Fin (n + 1) → ℂ` whose projectivization `[v]` lies in `X`, and the *affine
cone* `ComplexAnalytic.affineCone X` adjoins the origin `0`. When `X` is nonempty and closed in
`ℙ ℂ (Fin (n + 1) → ℂ)`, `affineCone X` coincides with the closure of `puncturedAffineCone X` in
`Fin (n + 1) → ℂ`.

Pulling back local holomorphic chart equations along the homogeneous-ratio charts of
`ℙ ℂ (Fin (n + 1) → ℂ)` shows that `puncturedAffineCone X` is complex-analytic in
`puncturedSpace (n + 1)` whenever `X` is a global manifold complex-analytic set. Because radial
orbits accumulate at every nonzero point, any `ℂˣ`-invariant subset of an open set avoiding `0`
has empty `0`-dimensional regular locus. Finally, Cartan's homogeneous Taylor expansion argument at
the vertex `0`, combined with Hilbert's basis theorem on `MvPolynomial (Fin (n + 1)) ℂ`, proves
under standard Lean axioms that `X` is cut out by finitely many homogeneous polynomials if and only
if `affineCone X` is complex-analytic at `0`.

## Main declarations

* `ComplexAnalytic.puncturedSpace`, `ComplexAnalytic.puncturedAffineCone`,
  `ComplexAnalytic.affineCone`
* `ComplexAnalytic.smul_mem_puncturedAffineCone`, `ComplexAnalytic.smul_mem_affineCone`,
  `ComplexAnalytic.closure_puncturedAffineCone_eq_affineCone`
* `ComplexAnalytic.isComplexAnalyticSetIn_puncturedAffineCone`
* `ComplexAnalytic.complexAnalyticRegLocus_zero_eq_empty_of_smul_mem`,
  `ComplexAnalytic.complexAnalyticRegLocus_zero_puncturedAffineCone_eq_empty`
* `ComplexAnalytic.exists_isHomogeneous_eval_eq_multilinearMap`
* `ComplexAnalytic.exists_complexProjectiveZeroLocus_of_complexAnalyticAt_affineCone`,
  `ComplexAnalytic.isComplexAnalyticSet_affineCone_complexProjectiveZeroLocus`,
  `ComplexAnalytic.complexAnalyticAt_affineCone_zero_iff`,
  `ComplexAnalytic.isComplexAnalyticSet_affineCone_iff`
-/

public section

open Filter Function MvPolynomial PaperLib.Geometry.Complex.Analytic Set TauCeti Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace ComplexAnalytic

/-! ### Punctured coordinate space and affine cones over projective subsets -/

/-- The punctured complex coordinate space `(Fin N → ℂ) \ {0}`. -/
def puncturedSpace (N : ℕ) : Set (Fin N → ℂ) := {v | v ≠ 0}

theorem puncturedSpace_def (N : ℕ) : puncturedSpace N = {v | v ≠ 0} := by rfl

@[simp, grind =]
theorem mem_puncturedSpace_iff {N : ℕ} {v : Fin N → ℂ} :
    v ∈ puncturedSpace N ↔ v ≠ 0 := by rfl

/-- The origin does not belong to `puncturedSpace N`. -/
theorem zero_notMem_puncturedSpace (N : ℕ) : (0 : Fin N → ℂ) ∉ puncturedSpace N := by
  simp

/-- The punctured coordinate space `puncturedSpace N` is open in `Fin N → ℂ`. -/
theorem isOpen_puncturedSpace (N : ℕ) : IsOpen (puncturedSpace N) := by
  exact isOpen_compl_singleton

/-- The punctured affine cone in `(Fin (n + 1) → ℂ) \ {0}` over a subset
`X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)`. -/
def puncturedAffineCone {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) : Set (Fin (n + 1) → ℂ) :=
  {v | ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ X}

theorem puncturedAffineCone_def {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    puncturedAffineCone X = {v | ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ X} := by rfl

/-- A nonzero vector `v` lies in `puncturedAffineCone X` if and only if `[v] ∈ X`. -/
theorem mem_puncturedAffineCone_iff {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    v ∈ puncturedAffineCone X ↔ Projectivization.mk ℂ v hv ∈ X := by
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩

@[simp]
theorem zero_notMem_puncturedAffineCone {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    (0 : Fin (n + 1) → ℂ) ∉ puncturedAffineCone X := by
  exact fun ⟨hv, _⟩ ↦ hv rfl

/-- Every point of `puncturedAffineCone X` is nonzero. -/
theorem puncturedAffineCone_subset_puncturedSpace {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    puncturedAffineCone X ⊆ puncturedSpace (n + 1) := by
  exact fun _ ⟨hv, _⟩ ↦ hv

@[simp]
theorem puncturedAffineCone_empty (n : ℕ) :
    puncturedAffineCone (∅ : Set (ℙ ℂ (Fin (n + 1) → ℂ))) = ∅ := by
  ext v; simp [puncturedAffineCone]

@[simp]
theorem puncturedAffineCone_univ (n : ℕ) :
    puncturedAffineCone (univ : Set (ℙ ℂ (Fin (n + 1) → ℂ))) = puncturedSpace (n + 1) := by
  ext v; simp [puncturedAffineCone]

/-- The punctured affine cone is invariant under multiplication by nonzero complex scalars. -/
theorem smul_mem_puncturedAffineCone {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    {v : Fin (n + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) (hv : v ∈ puncturedAffineCone X) :
    c • v ∈ puncturedAffineCone X := by
  obtain ⟨hv₀, hvX⟩ := hv
  have hcv : c • v ≠ 0 := smul_ne_zero hc hv₀
  have hmk : Projectivization.mk ℂ (c • v) hcv = Projectivization.mk ℂ v hv₀ :=
    (Projectivization.mk_eq_mk_iff' ℂ (c • v) v hcv hv₀).2 ⟨c, rfl⟩
  exact ⟨hcv, hmk ▸ hvX⟩

/-- The affine cone `insert 0 (puncturedAffineCone X)` in `Fin (n + 1) → ℂ` over a subset
`X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)`. -/
def affineCone {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) : Set (Fin (n + 1) → ℂ) :=
  insert 0 (puncturedAffineCone X)

theorem affineCone_def {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    affineCone X = insert 0 (puncturedAffineCone X) := by rfl

@[simp]
theorem zero_mem_affineCone {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    (0 : Fin (n + 1) → ℂ) ∈ affineCone X := by
  exact mem_insert 0 _

/-- The punctured affine cone is contained in the affine cone. -/
theorem subset_affineCone {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    puncturedAffineCone X ⊆ affineCone X := by
  exact subset_insert 0 _

/-- A nonzero vector `v` lies in `affineCone X` if and only if `[v] ∈ X`. -/
theorem mem_affineCone_iff {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    v ∈ affineCone X ↔ Projectivization.mk ℂ v hv ∈ X := by
  rw [affineCone, mem_insert_iff, or_iff_right hv, mem_puncturedAffineCone_iff hv]

@[simp]
theorem affineCone_inter_puncturedSpace {n : ℕ} (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    affineCone X ∩ puncturedSpace (n + 1) = puncturedAffineCone X := by
  ext v
  simp only [affineCone, mem_inter_iff, mem_insert_iff, mem_puncturedSpace_iff]
  exact ⟨fun ⟨h, hv⟩ ↦ h.resolve_left hv, fun hv ↦ ⟨Or.inr hv, hv.1⟩⟩

@[simp]
theorem affineCone_empty (n : ℕ) :
    affineCone (∅ : Set (ℙ ℂ (Fin (n + 1) → ℂ))) = {0} := by
  simp [affineCone]

@[simp]
theorem affineCone_univ (n : ℕ) :
    affineCone (univ : Set (ℙ ℂ (Fin (n + 1) → ℂ))) = univ := by
  ext v
  by_cases hv : v = 0
  · simp [hv]
  · simp [affineCone, hv]

/-- The affine cone `affineCone X` is invariant under multiplication by all scalars `c : ℂ`,
including `c = 0`. -/
theorem smul_mem_affineCone {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    {v : Fin (n + 1) → ℂ} (c : ℂ) (hv : v ∈ affineCone X) :
    c • v ∈ affineCone X := by
  by_cases hc : c = 0
  · simp [hc]
  · rcases hv with rfl | hv'
    · simp
    · exact subset_affineCone X (smul_mem_puncturedAffineCone hc hv')

/-- Whenever `X` is nonempty, the origin lies in the closure of `puncturedAffineCone X`. -/
theorem zero_mem_closure_puncturedAffineCone {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hX : X.Nonempty) : (0 : Fin (n + 1) → ℂ) ∈ closure (puncturedAffineCone X) := by
  obtain ⟨x, hx⟩ := hX
  induction x using Projectivization.ind with | h v hv =>
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let r : ℝ := ε / (2 * ‖v‖)
  have hr_pos : 0 < r := div_pos hε (mul_pos two_pos hv_pos)
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
  refine ⟨(r : ℂ) • v, smul_mem_puncturedAffineCone hrc_ne ⟨hv, hx⟩, ?_⟩
  rw [dist_zero_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hcalc : r * ‖v‖ = ε / 2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
  rw [hcalc]
  exact half_lt_self hε

/-- When `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is closed, `puncturedAffineCone X` is relatively closed in
`puncturedSpace (n + 1)`. -/
theorem closure_puncturedAffineCone_inter_puncturedSpace_eq {n : ℕ}
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X) :
    closure (puncturedAffineCone X) ∩ puncturedSpace (n + 1) = puncturedAffineCone X := by
  refine Subset.antisymm (fun v ⟨hvcl, hv0⟩ ↦ ?_)
    (subset_inter subset_closure (puncturedAffineCone_subset_puncturedSpace X))
  by_contra hvX
  have hv_not : Projectivization.mk ℂ v hv0 ∉ X :=
    fun h ↦ hvX ((mem_puncturedAffineCone_iff hv0).2 h)
  let p : puncturedSpace (n + 1) → ℙ ℂ (Fin (n + 1) → ℂ) :=
    fun w ↦ Projectivization.mk ℂ w.1 w.2
  have hp_cont : Continuous p := Projectivization.continuous_mk continuous_subtype_val _
  let U : Set (Fin (n + 1) → ℂ) := Subtype.val '' (p ⁻¹' Xᶜ)
  have hUo : IsOpen U :=
    (isOpen_puncturedSpace (n + 1)).isOpenMap_subtype_val _ (hX.isOpen_compl.preimage hp_cont)
  have hvU : v ∈ U := ⟨⟨v, hv0⟩, hv_not, rfl⟩
  obtain ⟨w, ⟨⟨w', hw'0⟩, hw'not, rfl⟩, hwcone⟩ := _root_.mem_closure_iff.1 hvcl U hUo hvU
  exact hw'not ((mem_puncturedAffineCone_iff hw'0).1 hwcone)

/-- When `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is nonempty and closed, the closure of
`puncturedAffineCone X` in `Fin (n + 1) → ℂ` equals `affineCone X`. -/
theorem closure_puncturedAffineCone_eq_affineCone {n : ℕ}
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hXne : X.Nonempty) (hXcl : IsClosed X) :
    closure (puncturedAffineCone X) = affineCone X := by
  refine Subset.antisymm (fun v hvcl ↦ ?_) ?_
  · by_cases hv : v = 0
    · simp [hv]
    · exact subset_affineCone X
        (closure_puncturedAffineCone_inter_puncturedSpace_eq hXcl ▸ ⟨hvcl, hv⟩)
  · rw [affineCone, insert_subset_iff]
    exact ⟨zero_mem_closure_puncturedAffineCone hXne, subset_closure⟩

/-! ### Complex-analyticity of punctured affine cones -/

/-- Pulling back a global manifold complex-analytic subset `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` to nonzero
homogeneous coordinates yields a complex-analytic subset of `puncturedSpace (n + 1)`. -/
theorem isComplexAnalyticSetIn_puncturedAffineCone {n : ℕ}
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsMComplexAnalyticSet (Fin n → ℂ) X) :
    IsComplexAnalyticSetIn (puncturedAffineCone X) (puncturedSpace (n + 1)) := by
  refine isComplexAnalyticSetIn_iff.2 ⟨puncturedAffineCone_subset_puncturedSpace X, fun v₀ hv₀ ↦ ?_⟩
  rw [mem_puncturedSpace_iff] at hv₀
  obtain ⟨j, hv₀j⟩ : ∃ j, v₀ j ≠ 0 := by simpa [Function.ne_iff] using hv₀
  let φ : (Fin (n + 1) → ℂ) → Fin n → ℂ := fun v k ↦ v (j.succAbove k) / v j
  have hx₀src : Projectivization.mk ℂ v₀ hv₀ ∈
      (Projectivization.affineOpenPartialHomeomorph (K := ℂ) j).source := by
    rw [Projectivization.affineOpenPartialHomeomorph_toPartialEquiv,
      Projectivization.affineChart_source, Projectivization.mk_mem_affineOpen_iff]
    exact hv₀j
  have hchart : ComplexAnalyticAt
      ((Projectivization.affineOpenPartialHomeomorph (K := ℂ) j).symm ⁻¹' X) (φ v₀) := by
    have hx₀ := (mComplexAnalyticAt_iff_of_mem_atlas
      (Projectivization.affineOpenPartialHomeomorph_mem_atlas j) hx₀src).1
      (hX.mComplexAnalyticAt (Projectivization.mk ℂ v₀ hv₀))
    rwa [Projectivization.coe_affineOpenPartialHomeomorph, Projectivization.affineChart_mk] at hx₀
  have hcoord (l : Fin (n + 1)) : AnalyticAt ℂ (fun v : Fin (n + 1) → ℂ ↦ v l) v₀ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) l).analyticAt v₀
  have hφ : AnalyticAt ℂ φ v₀ :=
    analyticAt_pi_iff.2 fun k ↦ (hcoord (j.succAbove k)).div (hcoord j) hv₀j
  refine (hchart.preimage hφ).congr ?_
  have hUj : {v : Fin (n + 1) → ℂ | v j ≠ 0} ∈ 𝓝 v₀ :=
    (isOpen_compl_singleton.preimage (continuous_apply j)).mem_nhds hv₀j
  filter_upwards [hUj] with v hvj
  have hv : v ≠ 0 := Function.ne_iff.2 ⟨j, hvj⟩
  have hmk : (Projectivization.affineOpenPartialHomeomorph (K := ℂ) j).symm (φ v) =
      Projectivization.mk ℂ v hv := by
    rw [Projectivization.coe_affineOpenPartialHomeomorph_symm,
      Projectivization.affineChart_symm_apply]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ v _ hv).2
      ⟨(v j)⁻¹, (Fin.insertNth_one_div_eq_inv_smul j v hvj).symm⟩
  simp only [mem_preimage, hmk, mem_puncturedAffineCone_iff hv]

/-! ### Empty zero-dimensional regular locus of `ℂˣ`-invariant sets -/

/-- Any subset `S` invariant under nonzero complex scalar multiplication has empty `0`-dimensional
complex-analytic regular locus inside any ambient set `U` not containing `0`. -/
theorem complexAnalyticRegLocus_zero_eq_empty_of_smul_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ} (e : E ≃L[ℂ] Fin N → ℂ)
    {S U : Set E} (h0 : (0 : E) ∉ U) (hsmul : ∀ c : ℂ, c ≠ 0 → ∀ v ∈ S, c • v ∈ S) :
    complexAnalyticRegLocus e 0 S U = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv ↦ ?_
  obtain ⟨hvS, W, hWo, hvW, hWU, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hv
  have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hWU hvW)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨O, hOo, hO⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hsW.isDiscrete v ⟨hvS, hvW⟩
  have hvO : v ∈ O := (hO.symm ▸ mem_singleton v).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hWo.inter hOo) v ⟨hvW, hvO⟩
  let δ : ℝ := ε / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hv_pos)
  let c : ℂ := ((1 + δ : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hsub : c • v - v = (δ : ℂ) • v :=
    calc
      c • v - v = c • v - (1 : ℂ) • v := by rw [one_smul]
      _ = (c - 1) • v := (sub_smul c 1 v).symm
      _ = (δ : ℂ) • v := by simp [c]
  have hmem_ball : c • v ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hcalc : δ * ‖v‖ = ε / 2 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
    rw [hcalc]
    exact half_lt_self hε
  obtain ⟨hcvW, hcvO⟩ := hball hmem_ball
  have hcv_eq : c • v = v :=
    mem_singleton_iff.1 (hO ▸ ⟨hcvO, hsmul c hc0 v hvS, hcvW⟩)
  have hzero : (δ : ℂ) • v = 0 := by rw [← hsub, hcv_eq, sub_self]
  exact smul_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') hv0 hzero

/-- The `0`-dimensional complex-analytic regular locus of any punctured affine cone in
`puncturedSpace (n + 1)` is empty. -/
@[simp]
theorem complexAnalyticRegLocus_zero_puncturedAffineCone_eq_empty {n m : ℕ}
    (e : (Fin (n + 1) → ℂ) ≃L[ℂ] Fin m → ℂ) (X : Set (ℙ ℂ (Fin (n + 1) → ℂ))) :
    complexAnalyticRegLocus e 0 (puncturedAffineCone X) (puncturedSpace (n + 1)) = ∅ :=
  complexAnalyticRegLocus_zero_eq_empty_of_smul_mem e (zero_notMem_puncturedSpace (n + 1))
    fun _ hc _ hv ↦ smul_mem_puncturedAffineCone hc hv

/-! ### Cartan's homogeneous Taylor cone criterion for projective algebraicity -/

/-- Every `d`-multilinear form on a finite coordinate module `σ → R` over a commutative semiring
`R` is represented along the diagonal by a homogeneous polynomial of degree `d` in
`MvPolynomial σ R`. -/
theorem exists_isHomogeneous_eval_eq_multilinearMap {R σ : Type*} [CommSemiring R] [Finite σ]
    (d : ℕ) (M : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ σ → R) R) :
    ∃ P : MvPolynomial σ R, P.IsHomogeneous d ∧ ∀ v : σ → R, eval v P = M (fun _ ↦ v) := by
  classical
  cases nonempty_fintype σ
  induction d with
  | zero =>
    refine ⟨C (M 0), isHomogeneous_C σ (M 0), fun v ↦ ?_⟩
    rw [eval_C]
    exact congrArg M (Subsingleton.elim 0 (fun _ ↦ v))
  | succ d ih =>
    choose P hPhom hPeval using fun i : σ ↦ ih (M.curryLeft (Pi.single i 1))
    refine ⟨∑ i : σ, MvPolynomial.X i * P i, ?_, fun v ↦ ?_⟩
    · rw [Nat.add_comm d 1]
      exact IsHomogeneous.sum Finset.univ (fun i ↦ MvPolynomial.X i * P i) (1 + d)
        fun i _ ↦ (isHomogeneous_X R i).mul (hPhom i)
    · have hv_eq : v = ∑ i : σ, v i • Pi.single i (1 : R) := by
        ext j
        simp [Pi.single_apply]
      have hcurry : M.curryLeft v = ∑ i : σ, v i • M.curryLeft (Pi.single i 1) := by
        conv_lhs => rw [hv_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      have hcons : (fun _ : Fin (d + 1) ↦ v) = Fin.cons v (fun _ : Fin d ↦ v) := by
        ext k
        cases k using Fin.cases <;> rfl
      rw [hcons, ← M.curryLeft_apply, hcurry, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_mul, eval_X, hPeval i, smul_apply, smul_eq_mul]

/-- **Cartan's homogeneous Taylor cone theorem.** If the affine cone `affineCone X` over
`X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is complex-analytic at the vertex `0`, then `X` is the projective zero
locus of a finite family of homogeneous polynomials. -/
theorem exists_complexProjectiveZeroLocus_of_complexAnalyticAt_affineCone {n : ℕ}
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (h0 : ComplexAnalyticAt (affineCone X) 0) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p := by
  classical
  obtain ⟨W, hWo, h0W, r, f, hf, hWX⟩ := h0.exists_isOpen
  choose P hPhom hPeval using fun jk : Fin r × ℕ ↦
    exists_isHomogeneous_eval_eq_multilinearMap jk.2
      (iteratedFDeriv ℂ jk.2 (f jk.1) 0).toMultilinearMap
  have hXP : X = complexProjectiveZeroLocus P := by
    ext L
    induction L using Projectivization.ind with | h v hv =>
    rw [complexProjectiveZeroLocus_mk_iff hPhom v hv]
    have hsmul_W (w : Fin (n + 1) → ℂ) : ∀ᶠ ξ : ℂ in 𝓝 0, ξ • w ∈ W := by
      have hcont : Continuous (fun ξ : ℂ ↦ ξ • w) := continuous_id.smul continuous_const
      exact (hcont.tendsto' 0 0 (zero_smul ℂ w)).eventually (hWo.mem_nhds h0W)
    constructor
    · intro hvX ⟨j, k⟩
      rw [hPeval (j, k)]
      change iteratedFDeriv ℂ k (f j) 0 (fun _ ↦ v) = 0
      refine ((hf j 0 h0W).eventually_apply_add_smul_eq_zero_iff.1 ?_) k
      filter_upwards [hsmul_W v] with ξ hξW
      rw [zero_add]
      have hmem : ξ • v ∈ affineCone X ∩ W :=
        ⟨smul_mem_affineCone ξ (subset_affineCone X ((mem_puncturedAffineCone_iff hv).2 hvX)), hξW⟩
      rw [hWX] at hmem
      exact hmem.1 j
    · intro hall
      have hline (j : Fin r) : ∀ᶠ ξ : ℂ in 𝓝 0, f j (ξ • v) = 0 := by
        simpa only [zero_add] using (hf j 0 h0W).eventually_apply_add_smul_eq_zero_iff.2 fun k ↦ by
          have hk := hall (j, k)
          rw [hPeval (j, k)] at hk
          exact hk
      have hev : ∀ᶠ ξ : ℂ in 𝓝 0, ξ • v ∈ affineCone X ∩ W := by
        filter_upwards [eventually_all.2 hline, hsmul_W v] with ξ hξf hξW
        rw [hWX]
        exact ⟨hξf, hξW⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      let ξ₀ : ℂ := ((ε / 2 : ℝ) : ℂ)
      have hξ₀_ne : ξ₀ ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε).ne'
      have hξ₀_mem : ξ₀ • v ∈ affineCone X := by
        refine (hball ?_).1
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
      have hξ₀v_ne : ξ₀ • v ≠ 0 := smul_ne_zero hξ₀_ne hv
      have hmk : Projectivization.mk ℂ (ξ₀ • v) hξ₀v_ne = Projectivization.mk ℂ v hv :=
        (Projectivization.mk_eq_mk_iff' ℂ _ v hξ₀v_ne hv).2 ⟨ξ₀, rfl⟩
      exact hmk ▸ (mem_affineCone_iff hξ₀v_ne).1 hξ₀_mem
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (Ideal.span (Set.range P))
  have hq_mem (q : s) : (q : MvPolynomial (Fin (n + 1)) ℂ) ∈ Ideal.span (Set.range P) := by
    rw [← hs]
    exact Submodule.subset_span q.2
  choose c hc using fun q : s ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (hq_mem q)
  let F : Finset (Fin r × ℕ) := Finset.univ.biUnion fun q : s ↦ (c q).support
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let p : Fin (Fintype.card F) → MvPolynomial (Fin (n + 1)) ℂ := fun i ↦ P (e.symm i).1
  have hspan : Ideal.span (Set.range p) = Ideal.span (Set.range P) := by
    refine le_antisymm (Ideal.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span (mem_range_self _)
    · rw [← hs]
      refine Ideal.span_le.2 fun q hqs ↦ ?_
      have hcq : q = (c ⟨q, hqs⟩).sum fun idx a ↦ a • P idx := (hc ⟨q, hqs⟩).symm
      rw [hcq, Finsupp.sum]
      refine sum_mem fun idx hidx ↦ ?_
      have hidxF : idx ∈ F := Finset.mem_biUnion.2 ⟨⟨q, hqs⟩, Finset.mem_univ _, hidx⟩
      have hmem : P idx ∈ Set.range p := ⟨e ⟨idx, hidxF⟩, by simp [p]⟩
      exact Submodule.smul_mem _ _ (Ideal.subset_span hmem)
  exact ⟨Fintype.card F, p, fun i ↦ (e.symm i).1.2, fun i ↦ hPhom (e.symm i).1,
    hXP.trans (complexProjectiveZeroLocus_eq_of_span_eq hspan.symm)⟩

/-- For any finite family of homogeneous polynomials over `ℂ`, the affine cone over
`complexProjectiveZeroLocus p` is a global complex-analytic set in `Fin (n + 1) → ℂ`. -/
theorem isComplexAnalyticSet_affineCone_complexProjectiveZeroLocus {n : ℕ} {ι : Type*} [Finite ι]
    {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) :
    IsComplexAnalyticSet (affineCone (complexProjectiveZeroLocus p)) := by
  cases nonempty_fintype ι
  by_cases hne : (complexProjectiveZeroLocus p).Nonempty
  · obtain ⟨L, hL⟩ := hne
    have h0 (i : ι) : eval 0 (p i) = 0 :=
      (mem_complexProjectiveZeroLocus.1 hL) i 0 (Submodule.zero_mem _)
    have heq : affineCone (complexProjectiveZeroLocus p) = ⋂ i : ι, {v | eval v (p i) = 0} := by
      ext v
      simp only [mem_iInter, mem_ofPred_eq]
      by_cases hv : v = 0
      · subst hv
        exact ⟨fun _ ↦ h0, fun _ ↦ zero_mem_affineCone _⟩
      · rw [mem_affineCone_iff hv, complexProjectiveZeroLocus_mk_iff hp v hv]
    rw [heq]
    exact isComplexAnalyticSet_iff.2 fun x ↦ ComplexAnalyticAt.iInter fun i ↦
      (PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.isComplexAnalyticSet_setOf_eq_zero
        (AnalyticOnNhd.eval_mvPolynomial (p i))).complexAnalyticAt x
  · rw [not_nonempty_iff_eq_empty.1 hne, affineCone_empty]
    have heq : ({0} : Set (Fin (n + 1) → ℂ)) = ⋂ j : Fin (n + 1), {v | v j = 0} := by
      ext v
      simp [funext_iff]
    rw [heq]
    exact isComplexAnalyticSet_iff.2 fun x ↦ ComplexAnalyticAt.iInter fun j ↦
      PaperLib.Geometry.Complex.Analytic.AnalyticAt.complexAnalyticAt_setOf_eq_zero
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) j).analyticAt x)

/-- The affine cone `affineCone X` over `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is complex-analytic at `0` if
and only if `X` is the projective zero locus of a finite family of homogeneous polynomials. -/
theorem complexAnalyticAt_affineCone_zero_iff {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} :
    ComplexAnalyticAt (affineCone X) 0 ↔
      ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
        (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p :=
  ⟨exists_complexProjectiveZeroLocus_of_complexAnalyticAt_affineCone,
    fun ⟨_, _, _, hp, hX⟩ ↦
      hX ▸ (isComplexAnalyticSet_affineCone_complexProjectiveZeroLocus hp).complexAnalyticAt 0⟩

/-- The affine cone `affineCone X` is globally complex-analytic in `Fin (n + 1) → ℂ` if and only if
it is complex-analytic at the vertex `0`. -/
theorem isComplexAnalyticSet_affineCone_iff {n : ℕ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} :
    IsComplexAnalyticSet (affineCone X) ↔ ComplexAnalyticAt (affineCone X) 0 :=
  ⟨fun h ↦ h.complexAnalyticAt 0, fun h0 ↦ by
    obtain ⟨_, _, _, hp, rfl⟩ :=
      exists_complexProjectiveZeroLocus_of_complexAnalyticAt_affineCone h0
    exact isComplexAnalyticSet_affineCone_complexProjectiveZeroLocus hp⟩

end ComplexAnalytic
