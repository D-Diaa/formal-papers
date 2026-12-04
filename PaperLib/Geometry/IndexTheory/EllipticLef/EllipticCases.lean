/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CartanLocalization
public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Complexification, Lift Smoothness, and Degenerate Elliptic Cases

Provides the algebraic complexification, lift-smoothness theorem, and degenerate/zero-order cases
for the Atiyah–Bott elliptic Lefschetz fixed-point formula:

1. **Algebraic complexification** (`TauCeti.ComplexPair`): elementary pair-based complexification
   of any real vector space, preserving finite-dimensionality, kernels, cokernels, and traces.
2. **Local frame extensions and smoothness of geometric bundle lifts**: proves that any fiberwise
   lift `φ : f^* V → V` inducing a linear endomorphism `T : Γ(V) → Γ(V)` via
   `(T s)(x) = φ_x(s(f(x)))` is smooth in local trivializations.
3. **Degenerate and zero-order cases**: pure-proofs under standard Lean axioms of the Atiyah–Bott
   elliptic Lefschetz
   formula when `M` is empty, `dim M = 0`, `d = 0`, or the bundle fibre rank vanishes.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace TauCeti

/-! ### 1. Algebraic Complexification -/

section ComplexPairSection

/-- Algebraic complexification of a real vector space `U`, represented as pairs `(re, im)`. -/
@[ext]
structure ComplexPair (U : Type*) where
  /-- Real part. -/
  re : U
  /-- Imaginary part. -/
  im : U

namespace ComplexPair

section Group

variable {U : Type*} [AddCommGroup U]

instance : AddCommGroup (ComplexPair U) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  add_assoc _ _ _ := ComplexPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ComplexPair.ext (zero_add _) (zero_add _)
  add_zero _ := ComplexPair.ext (add_zero _) (add_zero _)
  nsmul_zero _ := ComplexPair.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ComplexPair.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ComplexPair.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ComplexPair.ext (SubNegMonoid.zsmul_succ' n a.re)
    (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a := ComplexPair.ext (SubNegMonoid.zsmul_neg' n a.re)
    (SubNegMonoid.zsmul_neg' n a.im)
  neg_add_cancel _ := ComplexPair.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ComplexPair.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ComplexPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

@[simp] theorem zero_re : (0 : ComplexPair U).re = 0 := rfl
@[simp] theorem zero_im : (0 : ComplexPair U).im = 0 := rfl
@[simp] theorem add_re (x y : ComplexPair U) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : ComplexPair U) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : ComplexPair U) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : ComplexPair U) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : ComplexPair U) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ComplexPair U) : (x - y).im = x.im - y.im := rfl

/-- Canonical real-linear inclusion `u ↦ (u, 0)` into `ComplexPair U`. -/
def ofReal (u : U) : ComplexPair U := ⟨u, 0⟩

@[simp] theorem ofReal_re (u : U) : (ofReal u).re = u := rfl
@[simp] theorem ofReal_im (u : U) : (ofReal u).im = 0 := rfl

end Group

section Module

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

instance : SMul ℂ (ComplexPair U) where
  smul z x := ⟨z.re • x.re - z.im • x.im, z.re • x.im + z.im • x.re⟩

@[simp] theorem csmul_re (z : ℂ) (x : ComplexPair U) :
    (z • x).re = z.re • x.re - z.im • x.im := rfl

@[simp] theorem csmul_im (z : ℂ) (x : ComplexPair U) :
    (z • x).im = z.re • x.im + z.im • x.re := rfl

instance : Module ℂ (ComplexPair U) where
  one_smul x := ComplexPair.ext (by simp) (by simp)
  mul_smul z w x := ComplexPair.ext
    (by simp only [csmul_re, csmul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, mul_smul]; abel)
    (by simp only [csmul_re, csmul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, mul_smul]; abel)
  smul_zero z := ComplexPair.ext (by simp) (by simp)
  smul_add z x y := ComplexPair.ext
    (by simp only [csmul_re, add_re, add_im, smul_add]; abel)
    (by simp only [csmul_im, add_re, add_im, smul_add]; abel)
  add_smul z w x := ComplexPair.ext
    (by simp only [csmul_re, add_re, Complex.add_re, Complex.add_im, add_smul]; abel)
    (by simp only [csmul_im, add_im, Complex.add_re, Complex.add_im, add_smul]; abel)
  zero_smul x := ComplexPair.ext (by simp) (by simp)

instance : Module ℝ (ComplexPair U) := Module.compHom (ComplexPair U) Complex.ofRealHom

instance : IsScalarTower ℝ ℂ (ComplexPair U) where
  smul_assoc r z x := by
    change ((r : ℂ) * z) • x = (r : ℂ) • (z • x)
    rw [mul_smul]

@[simp] theorem rsmul_re (r : ℝ) (x : ComplexPair U) : (r • x).re = r • x.re := by
  rw [show r • x = (r : ℂ) • x from rfl, csmul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, sub_zero]

@[simp] theorem rsmul_im (r : ℝ) (x : ComplexPair U) : (r • x).im = r • x.im := by
  rw [show r • x = (r : ℂ) • x from rfl, csmul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, add_zero]

/-- Complexification of a real-linear map `L : U →ₗ[ℝ] W`. -/
def map (L : U →ₗ[ℝ] W) : ComplexPair U →ₗ[ℂ] ComplexPair W where
  toFun x := ⟨L x.re, L x.im⟩
  map_add' x y := ComplexPair.ext (map_add L _ _) (map_add L _ _)
  map_smul' z x := ComplexPair.ext (by simp) (by simp)

@[simp] theorem map_re (L : U →ₗ[ℝ] W) (x : ComplexPair U) : (map L x).re = L x.re := rfl
@[simp] theorem map_im (L : U →ₗ[ℝ] W) (x : ComplexPair U) : (map L x).im = L x.im := rfl

@[simp] theorem map_id : map (LinearMap.id (R := ℝ) (M := U)) = LinearMap.id := by
  ext x <;> rfl

theorem map_comp {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (L₁ : W →ₗ[ℝ] Z) (L₂ : U →ₗ[ℝ] W) :
    map (L₁.comp L₂) = (map L₁).comp (map L₂) := by
  ext x <;> rfl

/-- Decomposition of any `x : ComplexPair U` as `ofReal x.re + I • ofReal x.im`. -/
theorem eq_ofReal_add_I_smul (x : ComplexPair U) :
    x = ofReal x.re + Complex.I • ofReal x.im :=
  ComplexPair.ext (by simp) (by simp)

/-- Lift a finite `ℝ`-basis of `U` to a `ℂ`-basis of `ComplexPair U`. -/
def finBasisLift {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ U) :
    Module.Basis ι ℂ (ComplexPair U) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i ↦ ⟨b.repr x.re i, b.repr x.im i⟩
      invFun := fun f ↦ ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).re)),
        b.repr.symm (Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).im))⟩
      map_add' := fun x y ↦ by funext i; apply Complex.ext <;> simp
      map_smul' := fun z x ↦ by funext i; apply Complex.ext <;> simp [sub_eq_add_neg]
      left_inv := fun x ↦ ComplexPair.ext
        (by
          have h : Finsupp.equivFunOnFinite.symm (fun i ↦ b.repr x.re i) = b.repr x.re := by
            ext i; simp
          exact (congrArg b.repr.symm h).trans (b.repr.symm_apply_apply x.re))
        (by
          have h : Finsupp.equivFunOnFinite.symm (fun i ↦ b.repr x.im i) = b.repr x.im := by
            ext i; simp
          exact (congrArg b.repr.symm h).trans (b.repr.symm_apply_apply x.im))
      right_inv := fun f ↦ by
        funext i; apply Complex.ext <;> simp }

@[simp]
theorem finBasisLift_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ U) (i : ι) :
    finBasisLift b i = ofReal (b i) := by
  classical
  refine ComplexPair.ext ?_ ?_
  · have h : Finsupp.equivFunOnFinite.symm
        (fun j ↦ (Pi.single (M := fun _ : ι ↦ ℂ) i (1 : ℂ) j).re) =
        Finsupp.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    change b.repr.symm (Finsupp.equivFunOnFinite.symm
      (fun j ↦ (Pi.single (M := fun _ : ι ↦ ℂ) i (1 : ℂ) j).re)) = b i
    rw [h, ← b.repr_self i, b.repr.symm_apply_apply]
  · have h : Finsupp.equivFunOnFinite.symm
        (fun j ↦ (Pi.single (M := fun _ : ι ↦ ℂ) i (1 : ℂ) j).im) = 0 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    change b.repr.symm (Finsupp.equivFunOnFinite.symm
      (fun j ↦ (Pi.single (M := fun _ : ι ↦ ℂ) i (1 : ℂ) j).im)) = 0
    rw [h, map_zero]

@[simp]
theorem finBasisLift_repr {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ U)
    (x : ComplexPair U) (i : ι) :
    (finBasisLift b).repr x i = ⟨b.repr x.re i, b.repr x.im i⟩ := rfl

/-- `ComplexPair U` is finite-dimensional over `ℂ` whenever `U` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_of_real [FiniteDimensional ℝ U] :
    FiniteDimensional ℂ (ComplexPair U) :=
  Module.Finite.of_basis (finBasisLift (Module.finBasis ℝ U))

/-- Conversely, `FiniteDimensional ℂ (ComplexPair U)` implies `FiniteDimensional ℝ U`. -/
theorem finiteDimensional_real_of_complex [FiniteDimensional ℂ (ComplexPair U)] :
    FiniteDimensional ℝ U := by
  let _ : FiniteDimensional ℝ (ComplexPair U) := FiniteDimensional.trans ℝ ℂ (ComplexPair U)
  let p : ComplexPair U →ₗ[ℝ] U :=
    { toFun := ComplexPair.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ rsmul_re r x }
  have hsurj : Function.Surjective p := fun u ↦ ⟨ofReal u, rfl⟩
  exact Module.Finite.of_surjective p hsurj

/-- The complex trace of `ComplexPair.map T` equals the cast of the real trace of `T`. -/
theorem trace_map [FiniteDimensional ℝ U] (T : U →ₗ[ℝ] U) :
    LinearMap.trace ℂ (ComplexPair U) (map T) = (LinearMap.trace ℝ U T : ℂ) := by
  let b := Module.finBasis ℝ U
  let bc := finBasisLift b
  rw [LinearMap.trace_eq_matrix_trace ℂ bc, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  apply Complex.ext
  · change b.repr (T (bc i).re) i = b.repr (T (b i)) i
    simp [bc]
  · change b.repr (T (bc i).im) i = 0
    simp [bc]

/-- Kernel equivalence `ker (ComplexPair.map L) ≃ₗ[ℂ] ComplexPair (ker L)`. -/
def kerEquiv (L : U →ₗ[ℝ] W) :
    LinearMap.ker (map L) ≃ₗ[ℂ] ComplexPair (LinearMap.ker L) where
  toFun x := ⟨⟨x.1.re, LinearMap.mem_ker.mpr (congrArg ComplexPair.re (LinearMap.mem_ker.mp x.2))⟩,
    ⟨x.1.im, LinearMap.mem_ker.mpr (congrArg ComplexPair.im (LinearMap.mem_ker.mp x.2))⟩⟩
  invFun y := ⟨⟨y.re.1, y.im.1⟩, LinearMap.mem_ker.mpr
    (ComplexPair.ext (LinearMap.mem_ker.mp y.re.2) (LinearMap.mem_ker.mp y.im.2))⟩
  map_add' _ _ := ComplexPair.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' _ _ := ComplexPair.ext (Subtype.ext rfl) (Subtype.ext rfl)
  left_inv _ := Subtype.ext (ComplexPair.ext rfl rfl)
  right_inv _ := ComplexPair.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Cokernel equivalence `(ComplexPair W ⧸ range (map L)) ≃ₗ[ℂ] ComplexPair (W ⧸ range L)`. -/
def cokerEquiv (L : U →ₗ[ℝ] W) :
    (ComplexPair W ⧸ LinearMap.range (map L)) ≃ₗ[ℂ]
      ComplexPair (W ⧸ LinearMap.range L) :=
  let proj : ComplexPair W →ₗ[ℂ] ComplexPair (W ⧸ LinearMap.range L) :=
    { toFun := fun w ↦ ⟨Submodule.Quotient.mk w.re, Submodule.Quotient.mk w.im⟩
      map_add' := fun _ _ ↦ ComplexPair.ext rfl rfl
      map_smul' := fun _ _ ↦ ComplexPair.ext rfl rfl }
  LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.range (map L)) proj
      (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        exact ComplexPair.ext
          ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x.re, rfl⟩)
          ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x.im, rfl⟩)))
    ⟨by
        intro q₁ q₂ hq
        obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        have hre : Submodule.Quotient.mk (p := LinearMap.range L) w₁.re =
            Submodule.Quotient.mk w₂.re := congrArg ComplexPair.re hq
        have him : Submodule.Quotient.mk (p := LinearMap.range L) w₁.im =
            Submodule.Quotient.mk w₂.im := congrArg ComplexPair.im hq
        obtain ⟨u₁, hu₁⟩ := (Submodule.Quotient.eq (LinearMap.range L)).mp hre
        obtain ⟨u₂, hu₂⟩ := (Submodule.Quotient.eq (LinearMap.range L)).mp him
        exact (Submodule.Quotient.eq (LinearMap.range (map L))).mpr
          ⟨⟨u₁, u₂⟩, ComplexPair.ext hu₁ hu₂⟩,
      by
        rintro ⟨q₁, q₂⟩
        obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        exact ⟨Submodule.Quotient.mk ⟨w₁, w₂⟩, ComplexPair.ext rfl rfl⟩⟩

theorem trace_restrict_map_ker (L : U →ₗ[ℝ] W) [FiniteDimensional ℝ (LinearMap.ker L)]
    (Tpos : U →ₗ[ℝ] U)
    (hker : ∀ u ∈ LinearMap.ker L, Tpos u ∈ LinearMap.ker L)
    (hkerC : ∀ u ∈ LinearMap.ker (map L), map Tpos u ∈ LinearMap.ker (map L)) :
    LinearMap.trace ℂ (LinearMap.ker (map L)) ((map Tpos).restrict hkerC) =
      (LinearMap.trace ℝ (LinearMap.ker L) (Tpos.restrict hker) : ℂ) := by
  let _ : FiniteDimensional ℂ (ComplexPair (LinearMap.ker L)) := finiteDimensional_of_real
  let _ : FiniteDimensional ℂ (LinearMap.ker (map L)) := (kerEquiv L).symm.finiteDimensional
  have hconj : (kerEquiv L).conj ((map Tpos).restrict hkerC) = map (Tpos.restrict hker) :=
    LinearMap.ext fun _ ↦ ComplexPair.ext (Subtype.ext rfl) (Subtype.ext rfl)
  rw [← LinearMap.trace_conj' ((map Tpos).restrict hkerC) (kerEquiv L), hconj, trace_map]

theorem trace_mapQ_map_coker (L : U →ₗ[ℝ] W) [FiniteDimensional ℝ (W ⧸ LinearMap.range L)]
    (Tneg : W →ₗ[ℝ] W)
    (hrange : ∀ w ∈ LinearMap.range L, Tneg w ∈ LinearMap.range L)
    (hrangeC : ∀ w ∈ LinearMap.range (map L), map Tneg w ∈ LinearMap.range (map L)) :
    LinearMap.trace ℂ (ComplexPair W ⧸ LinearMap.range (map L))
        (Submodule.mapQ (LinearMap.range (map L)) (LinearMap.range (map L)) (map Tneg) hrangeC) =
      (LinearMap.trace ℝ (W ⧸ LinearMap.range L)
        (Submodule.mapQ (LinearMap.range L) (LinearMap.range L) Tneg hrange) : ℂ) := by
  let _ : FiniteDimensional ℂ (ComplexPair (W ⧸ LinearMap.range L)) := finiteDimensional_of_real
  let _ : FiniteDimensional ℂ (ComplexPair W ⧸ LinearMap.range (map L)) :=
    (cokerEquiv L).symm.finiteDimensional
  have hconj :
      (cokerEquiv L).conj
          (Submodule.mapQ (LinearMap.range (map L)) (LinearMap.range (map L)) (map Tneg) hrangeC) =
        map (Submodule.mapQ (LinearMap.range L) (LinearMap.range L) Tneg hrange) := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨w₁, hw₁⟩ := Submodule.Quotient.mk_surjective _ q.re
    obtain ⟨w₂, hw₂⟩ := Submodule.Quotient.mk_surjective _ q.im
    have hq : q = cokerEquiv L (Submodule.Quotient.mk ⟨w₁, w₂⟩) :=
      ComplexPair.ext hw₁.symm hw₂.symm
    rw [hq, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact ComplexPair.ext rfl rfl
  rw [← LinearMap.trace_conj'
      (Submodule.mapQ (LinearMap.range (map L)) (LinearMap.range (map L)) (map Tneg) hrangeC)
      (cokerEquiv L), hconj, trace_map]

end Module

end ComplexPair

end ComplexPairSection

/-! ### 2. Local Extension of Frame Sections and Smoothness of Geometric Lifts -/

section LocalFrameExtension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ F] in
/-- Given a point `x₀ : M` and a model fibre vector `v : F`, there exists a global smooth section
`s : Cₛ^∞⟮I; F, V⟯` agreeing with `y ↦ (trivializationAt F V x₀).symmL ℝ y v` on a neighborhood
of `x₀`. -/
theorem exists_contMDiffSection_eq_symmL_nhds (x₀ : M) (v : F) :
    ∃ s : Cₛ^∞⟮I; F, V⟯,
      ∀ᶠ y in 𝓝 x₀, s y = (trivializationAt F V x₀).symmL ℝ y v := by
  let e := trivializationAt F V x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    e.open_baseSet.isClosed_compl isClosed_singleton
    (disjoint_singleton_right.mpr fun h ↦ h hx₀)
  let raw : ∀ y : M, V y := fun y ↦ χ y • e.symmL ℝ y v
  have hsmooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (raw y)) := by
    intro y
    by_cases hy : y ∈ e.baseSet
    · rw [e.contMDiffAt_section_iff hy]
      have hev : (fun z ↦ (e ⟨z, raw z⟩).2) =ᶠ[𝓝 y] (fun z ↦ χ z • v) := by
        filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
        change e.linearEquivAt ℝ z hz (χ z • e.symmL ℝ z v) = χ z • v
        rw [map_smul, e.symmL_apply hz, ← e.linearEquivAt_symm_apply (R := ℝ) z hz,
          LinearEquiv.apply_symm_apply]
      have hχs : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun z ↦ χ z • v) y :=
        (χ.contMDiff.of_le (by simp)).contMDiffAt.smul contMDiffAt_const
      exact hχs.congr_of_eventuallyEq hev
    · have hmem : ∀ᶠ z in 𝓝 y, χ z = 0 :=
        (eventually_nhdsSet_iff_forall.mp hχ0) y hy
      have hzero : (fun z ↦ TotalSpace.mk' F z (raw z)) =ᶠ[𝓝 y]
          (fun z ↦ TotalSpace.mk' F z (0 : V z)) := by
        filter_upwards [hmem] with z hz
        simp [raw, hz]
      have hz0 := contMDiff_zeroSection (𝕜 := ℝ) (IB := I) (F := F) (E := V) (n := ∞) y
      exact hz0.congr_of_eventuallyEq hzero
  refine ⟨⟨raw, hsmooth⟩, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x₀, χ y = 1 := (eventually_nhdsSet_iff_forall.mp hχ1) x₀ rfl
  filter_upwards [h1] with y hy
  change χ y • e.symmL ℝ y v = e.symmL ℝ y v
  rw [hy, one_smul]

omit [FiniteDimensional ℝ F] in
/-- Every fiber vector `v : V x₀` extends to a global smooth section `s : Cₛ^∞⟮I; F, V⟯` with
`s x₀ = v`. -/
theorem exists_contMDiffSection_eq_at (x₀ : M) (v : V x₀) :
    ∃ s : Cₛ^∞⟮I; F, V⟯, s x₀ = v := by
  let e := trivializationAt F V x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨s, hs⟩ := exists_contMDiffSection_eq_symmL_nhds I (V := V) x₀ (e ⟨x₀, v⟩).2
  refine ⟨s, ?_⟩
  rw [hs.self_of_nhds, e.symmL_apply hx₀, e.symm_apply_apply_mk hx₀]

/-- Any fiberwise bundle lift `φ : ∀ x, V (f x) →ₗ[ℝ] V x` that induces an endomorphism
`T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯` via `(T s)(x) = φ x (s (f x))` is smooth in local
trivializations: at every `x₀`, the coordinate representation `x ↦ e₀(φ x (e₁⁻¹(f x, v)))`
is `ContMDiffAt ∞` for every `v : F`. -/
theorem contMDiffAt_lift_trivialization
    (f : M → M) (hf : ContMDiff I I ∞ f)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (x₀ : M) (e₀ : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    (e₁ : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁]
    (hx₀ : x₀ ∈ e₀.baseSet) (hfx₀ : f x₀ ∈ e₁.baseSet) (v : F) :
    ContMDiffAt I 𝓘(ℝ, F) ∞
      (fun x ↦ (e₀ ⟨x, φ x (e₁.symmL ℝ (f x) v)⟩).2) x₀ := by
  let e1_at := trivializationAt F V (f x₀)
  have hfx₀_at : f x₀ ∈ e1_at.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x₀)
  let b := Module.finBasis ℝ F
  choose s hs using fun j : Fin (Module.finrank ℝ F) ↦
    exists_contMDiffSection_eq_symmL_nhds I (V := V) (f x₀) (b j)
  have hTs : ∀ j, ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x ↦ (e₀ ⟨x, T (s j) x⟩).2) x₀ := fun j ↦
    (e₀.contMDiffAt_section_iff hx₀).mp ((T (s j)).contMDiff x₀)
  have hcc : ContMDiffAt I 𝓘(ℝ, F) ∞
      (fun x ↦ e₁.coordChangeL ℝ e1_at (f x) v) x₀ := by
    have h1 := (contMDiffOn_coordChangeL (IB := I) (n := ∞) e₁ e1_at (f x₀)
      ⟨hfx₀, hfx₀_at⟩).contMDiffAt
      ((e₁.open_baseSet.inter e1_at.open_baseSet).mem_nhds ⟨hfx₀, hfx₀_at⟩)
    exact (h1.comp x₀ (hf x₀)).clm_apply contMDiffAt_const
  have hcoeff : ∀ j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ b.repr (e₁.coordChangeL ℝ e1_at (f x) v) j) x₀ := fun j ↦
    ((b.coord j).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp x₀ hcc
  have hsum : ContMDiffAt I 𝓘(ℝ, F) ∞
      (fun x ↦ ∑ j : Fin (Module.finrank ℝ F),
        b.repr (e₁.coordChangeL ℝ e1_at (f x) v) j • (e₀ ⟨x, T (s j) x⟩).2) x₀ :=
    ContMDiffAt.sum fun j _ ↦ (hcoeff j).smul (hTs j)
  refine hsum.congr_of_eventuallyEq ?_
  have hf_cont : ContinuousAt f x₀ := (hf x₀).continuousAt
  have hnhd_e₀ : ∀ᶠ x in 𝓝 x₀, x ∈ e₀.baseSet := e₀.open_baseSet.mem_nhds hx₀
  have hnhd_e₁ : ∀ᶠ x in 𝓝 x₀, f x ∈ e₁.baseSet :=
    hf_cont.preimage_mem_nhds (e₁.open_baseSet.mem_nhds hfx₀)
  have hnhd_at : ∀ᶠ x in 𝓝 x₀, f x ∈ e1_at.baseSet :=
    hf_cont.preimage_mem_nhds (e1_at.open_baseSet.mem_nhds hfx₀_at)
  have hnhd_s : ∀ᶠ x in 𝓝 x₀, ∀ j, s j (f x) = e1_at.symmL ℝ (f x) (b j) :=
    Filter.eventually_all.mpr fun j ↦ hf_cont.eventually (hs j)
  filter_upwards [hnhd_e₀, hnhd_e₁, hnhd_at, hnhd_s] with x hx0 hx1 hxat hxs
  have hsymm : e₁.symmL ℝ (f x) v =
      e1_at.symmL ℝ (f x) (e₁.coordChangeL ℝ e1_at (f x) v) := by
    rw [e1_at.symmL_apply hxat, e₁.symmL_apply hx1,
      e₁.coordChangeL_apply e1_at ⟨hx1, hxat⟩,
      e1_at.symm_apply_apply_mk hxat]
  change e₀.linearEquivAt ℝ x hx0 (φ x (e₁.symmL ℝ (f x) v)) =
    ∑ j, b.repr (e₁.coordChangeL ℝ e1_at (f x) v) j • (e₀ ⟨x, T (s j) x⟩).2
  rw [hsymm]
  conv_lhs => rw [← b.sum_repr (e₁.coordChangeL ℝ e1_at (f x) v)]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, map_smul, hT (s j) x, hxs j]
  rfl

end LocalFrameExtension

/-! ### 3. Proofs (under standard Lean axioms) of Degenerate and Zero-Order Cases -/

section FixedEndo

/-- Fiber transport at a fixed point, definitionally matching `fixedPointFiberEndo`. -/
def fixedFiberEndo {M : Type*} {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    (f : M → M) (φ : ∀ x, U (f x) →ₗ[ℝ] U x) (x : {x // f x = x}) :
    U x.1 →ₗ[ℝ] U x.1 :=
  @Eq.rec M (f x.1) (fun y _ ↦ U y →ₗ[ℝ] U x.1) (φ x.1) x.1 x.2

@[simp]
theorem fixedFiberEndo_apply {M : Type*} {U : M → Type*} [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] (f : M → M) (φ : ∀ x, U (f x) →ₗ[ℝ] U x) (x : {x // f x = x})
    (v : U x.1) :
    fixedFiberEndo f φ x v = φ x.1 (x.2.symm ▸ v) := by
  obtain ⟨x, hx⟩ := x
  have hrec : ∀ {y : M} (h : y = x) (L : U y →ₗ[ℝ] U x) (v : U x),
      (@Eq.rec M y (fun z _ ↦ U z →ₗ[ℝ] U x) L x h) v = L (h.symm ▸ v) := by
    rintro y rfl L v; rfl
  exact hrec hx (φ x) v

/-- Intertwining preserves the kernel. -/
theorem mapsTo_ker_of_comm {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup U₂] [Module ℝ U₂] {L : U₁ →ₗ[ℝ] U₂} {T₁ : U₁ →ₗ[ℝ] U₁} {T₂ : U₂ →ₗ[ℝ] U₂}
    (hcomm : T₂.comp L = L.comp T₁) : ∀ u ∈ LinearMap.ker L, T₁ u ∈ LinearMap.ker L := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have h := LinearMap.congr_fun hcomm u
  simp only [LinearMap.comp_apply] at h
  rw [← h, hu, map_zero]

/-- Intertwining preserves the range. -/
theorem mapsTo_range_of_comm {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup U₂] [Module ℝ U₂] {L : U₁ →ₗ[ℝ] U₂} {T₁ : U₁ →ₗ[ℝ] U₁} {T₂ : U₂ →ₗ[ℝ] U₂}
    (hcomm : T₂.comp L = L.comp T₁) : ∀ w ∈ LinearMap.range L, T₂ w ∈ LinearMap.range L := by
  rintro _ ⟨u, rfl⟩
  exact ⟨T₁ u, (LinearMap.congr_fun hcomm u).symm⟩

end FixedEndo

section DegenerateCases

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

private theorem trace_sub_trace_of_subsingleton {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup U₂] [Module ℝ U₂] [Subsingleton U₁] [Subsingleton U₂]
    (L : U₁ →ₗ[ℝ] U₂) (T₁ : U₁ →ₗ[ℝ] U₁) (T₂ : U₂ →ₗ[ℝ] U₂)
    (hcomm : T₂.comp L = L.comp T₁) :
    FiniteDimensional ℝ (LinearMap.ker L) ∧
      FiniteDimensional ℝ (U₂ ⧸ LinearMap.range L) ∧
      LinearMap.trace ℝ (LinearMap.ker L) (T₁.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (U₂ ⧸ LinearMap.range L)
          (Submodule.mapQ (LinearMap.range L) (LinearMap.range L) T₂
            (mapsTo_range_of_comm hcomm)) = 0 := by
  let _ : Subsingleton (LinearMap.ker L) := inferInstance
  let _ : Subsingleton (U₂ ⧸ LinearMap.range L) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim x y]
  refine ⟨inferInstance, inferInstance, ?_⟩
  have h1 : T₁.restrict (mapsTo_ker_of_comm hcomm) = 0 := Subsingleton.elim _ _
  have h2 : Submodule.mapQ (LinearMap.range L) (LinearMap.range L) T₂
      (mapsTo_range_of_comm hcomm) = 0 := Subsingleton.elim _ _
  rw [h1, h2, map_zero, map_zero, sub_self]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I] in
/-- **Case 1 (`IsEmpty M`)**: the elliptic Atiyah–Bott formula holds trivially on the empty
manifold. -/
theorem atiyahBott_elliptic_of_isEmpty [IsEmpty M]
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (f : M → M) [Fintype {x // f x = x}]
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
          (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
            (mapsTo_range_of_comm hcomm)) =
        ∑ x : {x // f x = x},
          (LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) -
            LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x)) /
            |localLefschetzDet I f x| := by
  let _ : Subsingleton Cₛ^∞⟮I; F, V⟯ := ⟨fun a b ↦ by ext x; exact IsEmpty.elim ‹IsEmpty M› x⟩
  let _ : Subsingleton Cₛ^∞⟮I; G, W⟯ := ⟨fun a b ↦ by ext x; exact IsEmpty.elim ‹IsEmpty M› x⟩
  let _ : IsEmpty {x // f x = x} := ⟨fun x ↦ IsEmpty.elim ‹IsEmpty M› x.1⟩
  obtain ⟨h1, h2, h3⟩ := trace_sub_trace_of_subsingleton D.1 Tpos Tneg hcomm
  exact ⟨h1, h2, by rw [h3, Fintype.sum_empty]⟩

omit [CompactSpace M] in
/-- **Case 2 (`finrank ℝ F = 0`, `0 < finrank ℝ E`)**: when the bundles have zero rank, every
fiber and section space is trivial. -/
theorem atiyahBott_elliptic_of_fiber_zero
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hdim : 0 < Module.finrank ℝ E)
    (hrF : Module.finrank ℝ F = 0)
    (f : M → M) [Fintype {x // f x = x}]
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
          (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
            (mapsTo_range_of_comm hcomm)) =
        ∑ x : {x // f x = x},
          (LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) -
            LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x)) /
            |localLefschetzDet I f x| := by
  have hVfin : ∀ x : M, FiniteDimensional ℝ (V x) := fun x ↦
    ((trivializationAt F V x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm.finiteDimensional
  have hWfin : ∀ x : M, FiniteDimensional ℝ (W x) := fun x ↦
    ((trivializationAt G W x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm.finiteDimensional
  have hVsub : ∀ x : M, Subsingleton (V x) := fun x ↦ by
    let _ : FiniteDimensional ℝ (V x) := hVfin x
    have hfr : Module.finrank ℝ (V x) = 0 := by
      have heq := ((trivializationAt F V x).linearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).finrank_eq
      omega
    exact Module.finrank_zero_iff.mp hfr
  have hWsub : ∀ x : M, Subsingleton (W x) := fun x ↦ by
    let _ : FiniteDimensional ℝ (W x) := hWfin x
    have hfr : Module.finrank ℝ (W x) = 0 := by
      rw [← hD.finrank_fiber_eq hdim (BoundarylessManifold.isInteriorPoint (I := I) (x := x))]
      have heq := ((trivializationAt F V x).linearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).finrank_eq
      omega
    exact Module.finrank_zero_iff.mp hfr
  let _ : Subsingleton Cₛ^∞⟮I; F, V⟯ := ⟨fun a b ↦ by ext x; exact (hVsub x).elim _ _⟩
  let _ : Subsingleton Cₛ^∞⟮I; G, W⟯ := ⟨fun a b ↦ by ext x; exact (hWsub x).elim _ _⟩
  obtain ⟨h1, h2, h3⟩ := trace_sub_trace_of_subsingleton D.1 Tpos Tneg hcomm
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  symm
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  let _ : Subsingleton (V x.1) := hVsub x.1
  let _ : Subsingleton (W x.1) := hWsub x.1
  have hv0 : fixedFiberEndo f φV x = 0 := Subsingleton.elim _ _
  have hw0 : fixedFiberEndo f φW x = 0 := Subsingleton.elim _ _
  rw [hv0, hw0, map_zero, map_zero, sub_self, zero_div]

private theorem trace_pullback_pi {N : Type*} [Finite N]
    {U : N → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, FiniteDimensional ℝ (U x)]
    (f : N → N) (φ : ∀ x, U (f x) →ₗ[ℝ] U x) [Fintype {x // f x = x}] :
    LinearMap.trace ℝ (∀ x, U x)
        ({ toFun := fun s x ↦ φ x (s (f x))
           map_add' := fun _ _ ↦ funext fun x ↦ map_add (φ x) _ _
           map_smul' := fun c _ ↦ funext fun x ↦ map_smul (φ x) c _ } :
          (∀ x, U x) →ₗ[ℝ] (∀ x, U x)) =
      ∑ x : {x // f x = x}, LinearMap.trace ℝ (U x.1) (fixedFiberEndo f φ x) := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let T : (∀ x, U x) →ₗ[ℝ] (∀ x, U x) :=
    { toFun := fun s x ↦ φ x (s (f x))
      map_add' := fun _ _ ↦ funext fun x ↦ map_add (φ x) _ _
      map_smul' := fun c _ ↦ funext fun x ↦ map_smul (φ x) c _ }
  let bx : ∀ x : N, Module.Basis (Fin (Module.finrank ℝ (U x))) ℝ (U x) :=
    fun x ↦ Module.finBasis ℝ (U x)
  let B : Module.Basis (Σ x : N, Fin (Module.finrank ℝ (U x))) ℝ (∀ x, U x) :=
    Pi.basis bx
  change LinearMap.trace ℝ (∀ x, U x) T = _
  rw [LinearMap.trace_eq_matrix_trace ℝ B]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma]
  have hdiag (x : N) :
      (∑ i : Fin (Module.finrank ℝ (U x)),
          (LinearMap.toMatrix B B T) ⟨x, i⟩ ⟨x, i⟩) =
        if hx : f x = x then LinearMap.trace ℝ (U x) (fixedFiberEndo f φ ⟨x, hx⟩) else 0 := by
    split_ifs with hx
    · rw [LinearMap.trace_eq_matrix_trace ℝ (bx x)]
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hB : B ⟨x, i⟩ = Pi.single x (bx x i) := by
        simp [B, Pi.basis_apply]
      have hrepr : B.repr (T (B ⟨x, i⟩)) ⟨x, i⟩ =
          (bx x).repr (T (B ⟨x, i⟩) x) i := by
        simp [B, Pi.basis_repr]
      rw [hrepr, hB]
      apply congrArg (fun v ↦ (bx x).repr v i)
      change φ x (Pi.single x (bx x i) (f x)) = fixedFiberEndo f φ ⟨x, hx⟩ (bx x i)
      rw [fixedFiberEndo_apply]
      congr 1
      have hsingle : ∀ {y : N} (hy : y = x), Pi.single x (bx x i) y = hy.symm ▸ (bx x i) := by
        rintro y rfl; simp
      exact hsingle hx
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
      have hB : B ⟨x, i⟩ = Pi.single x (bx x i) := by
        simp [B]
      have hrepr : B.repr (T (B ⟨x, i⟩)) ⟨x, i⟩ = (bx x).repr (T (B ⟨x, i⟩) x) i := by
        simp [B, Pi.basis_repr]
      rw [hrepr, hB]
      change (bx x).repr (φ x (Pi.single x (bx x i) (f x))) i = 0
      rw [Pi.single_eq_of_ne hx, map_zero, map_zero, Finsupp.zero_apply]
  simp_rw [hdiag]
  rw [← Finset.sum_subset (Finset.filter_subset (fun x : N ↦ f x = x) Finset.univ)]
  · refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Subtype.ext rfl⟩)
      (fun x hx ↦ ?_)
    have hfx : f x = x := (Finset.mem_filter.mp hx).2
    simp [hfx]
  · intro x _ hx
    have hne : f x ≠ x := by simpa [Finset.mem_filter] using hx
    simp [hne]

private theorem trace_split_submodule {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (p : Submodule ℝ U) (T : U →ₗ[ℝ] U) (hp : ∀ u ∈ p, T u ∈ p) :
    LinearMap.trace ℝ U T =
      LinearMap.trace ℝ p (T.restrict hp) +
        LinearMap.trace ℝ (U ⧸ p) (Submodule.mapQ p p T hp) := by
  classical
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  let e : (p × q) ≃ₗ[ℝ] U := Submodule.prodEquivOfIsCompl p q hpq
  let eQ : q ≃ₗ[ℝ] (U ⧸ p) := (Submodule.quotientEquivOfIsCompl p q hpq).symm
  let bp := Module.finBasis ℝ p
  let bq := Module.finBasis ℝ q
  let b : Module.Basis (Fin (Module.finrank ℝ p) ⊕ Fin (Module.finrank ℝ q)) ℝ U :=
    (bp.prod bq).map e
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ bp,
    LinearMap.trace_eq_matrix_trace ℝ (bq.map eQ)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbi : T (b (Sum.inl i)) = e (T.restrict hp (bp i), 0) := by simp [b, e]
    rw [hbi]; simp [b]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    set u := e.symm (T (bq j))
    have hbj : T (b (Sum.inr j)) = e u := by
      have h1 : b (Sum.inr j) = (bq j : U) := by simp [b, e]
      rw [h1, LinearEquiv.apply_symm_apply]
    have hq : Submodule.mapQ p p T hp (eQ (bq j)) = eQ u.2 := by
      have hT : T (bq j : U) = (u.1 : U) + (u.2 : U) := by
        simpa [e, u] using (LinearEquiv.apply_symm_apply e (T (bq j))).symm
      change Submodule.Quotient.mk (T (bq j : U)) = Submodule.Quotient.mk (u.2 : U)
      rw [hT, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero p).mpr u.1.2, zero_add]
    have hmap : (bq.map eQ).repr (Submodule.mapQ p p T hp ((bq.map eQ) j)) j = bq.repr u.2 j := by
      simp [hq]
    rw [hbj, hmap]; simp [b]

private theorem trace_sub_trace_of_finDim {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup U₂] [Module ℝ U₂] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂]
    (L : U₁ →ₗ[ℝ] U₂) (T₁ : U₁ →ₗ[ℝ] U₁) (T₂ : U₂ →ₗ[ℝ] U₂)
    (hcomm : T₂.comp L = L.comp T₁) :
    LinearMap.trace ℝ (LinearMap.ker L) (T₁.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (U₂ ⧸ LinearMap.range L)
          (Submodule.mapQ (LinearMap.range L) (LinearMap.range L) T₂
            (mapsTo_range_of_comm hcomm)) =
      LinearMap.trace ℝ U₁ T₁ - LinearMap.trace ℝ U₂ T₂ := by
  have hker := mapsTo_ker_of_comm hcomm
  have hrange := mapsTo_range_of_comm hcomm
  have hU₁ := trace_split_submodule (LinearMap.ker L) T₁ hker
  have hU₂ := trace_split_submodule (LinearMap.range L) T₂ hrange
  have hconj :
      L.quotKerEquivRange.conj (Submodule.mapQ (LinearMap.ker L) (LinearMap.ker L) T₁ hker) =
        T₂.restrict hrange := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨u, hu⟩ := y.2
    have hy : y = L.quotKerEquivRange (Submodule.Quotient.mk u) := by ext; exact hu.symm
    rw [hy, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    ext; exact (LinearMap.congr_fun hcomm u).symm
  have hmid :
      LinearMap.trace ℝ (U₁ ⧸ LinearMap.ker L)
          (Submodule.mapQ (LinearMap.ker L) (LinearMap.ker L) T₁ hker) =
        LinearMap.trace ℝ (LinearMap.range L) (T₂.restrict hrange) := by
    rw [← hconj, LinearMap.trace_conj']
  linarith

omit [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
/-- **Case 3 (`finrank ℝ E = 0`)**: on a 0-dimensional closed manifold, `M` is finite and discrete,
the section spaces are finite-dimensional, and the Atiyah–Bott formula reduces to the finite
Hopf trace formula. -/
theorem atiyahBott_elliptic_of_finrank_zero (hdim : Module.finrank ℝ E = 0)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (f : M → M) [Fintype {x // f x = x}]
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x))) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
          (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
            (mapsTo_range_of_comm hcomm)) =
        ∑ x : {x // f x = x},
          (LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) -
            LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x)) /
            |localLefschetzDet I f x| := by
  classical
  let _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsrc : (extChartAt I x).source = {x} := by
      ext y
      constructor
      · intro hy
        have h1 : extChartAt I x y = extChartAt I x x := Subsingleton.elim _ _
        exact (extChartAt I x).injOn hy (mem_extChartAt_source x) h1
      · rintro rfl; exact mem_extChartAt_source y
    rw [← hsrc]
    exact isOpen_extChartAt_source x
  let _ : DiscreteTopology M := hdisc
  let _ : Finite M := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x ↦
    ((trivializationAt F V x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm.finiteDimensional
  let _ : ∀ x, FiniteDimensional ℝ (W x) := fun x ↦
    ((trivializationAt G W x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm.finiteDimensional
  have hsmoothV : ∀ (s : ∀ x, V x),
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s x)) := fun s x ↦ by
    let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    rw [e.contMDiffAt_section_iff hx]
    have hev : (fun y ↦ (e ⟨y, s y⟩).2) =ᶠ[𝓝 x] Function.const M (e ⟨x, s x⟩).2 := by
      rw [nhds_discrete]
      exact Filter.eventually_pure.mpr rfl
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hsmoothW : ∀ (t : ∀ x, W x),
      ContMDiff I (I.prod 𝓘(ℝ, G)) ∞ (fun x ↦ TotalSpace.mk' G x (t x)) := fun t x ↦ by
    let e := trivializationAt G W x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    rw [e.contMDiffAt_section_iff hx]
    have hev : (fun y ↦ (e ⟨y, t y⟩).2) =ᶠ[𝓝 x] Function.const M (e ⟨x, t x⟩).2 := by
      rw [nhds_discrete]
      exact Filter.eventually_pure.mpr rfl
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  let eV : Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] (∀ x, V x) :=
    { toFun := fun s x ↦ s x
      invFun := fun s ↦ ⟨s, hsmoothV s⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eW : Cₛ^∞⟮I; G, W⟯ ≃ₗ[ℝ] (∀ x, W x) :=
    { toFun := fun t x ↦ t x
      invFun := fun t ↦ ⟨t, hsmoothW t⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : FiniteDimensional ℝ Cₛ^∞⟮I; F, V⟯ := eV.symm.finiteDimensional
  let _ : FiniteDimensional ℝ Cₛ^∞⟮I; G, W⟯ := eW.symm.finiteDimensional
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [trace_sub_trace_of_finDim D.1 Tpos Tneg hcomm]
  have htrV : LinearMap.trace ℝ Cₛ^∞⟮I; F, V⟯ Tpos =
      ∑ x : {x // f x = x}, LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) := by
    have heqV : eV.conj Tpos =
        ({ toFun := fun s x ↦ φV x (s (f x))
           map_add' := fun _ _ ↦ funext fun x ↦ map_add (φV x) _ _
           map_smul' := fun c _ ↦ funext fun x ↦ map_smul (φV x) c _ } :
          (∀ x, V x) →ₗ[ℝ] (∀ x, V x)) := by
      refine LinearMap.ext fun s ↦ funext fun x ↦ ?_
      exact hTpos (eV.symm s) x
    rw [← LinearMap.trace_conj' Tpos eV, heqV]
    exact trace_pullback_pi f φV
  have htrW : LinearMap.trace ℝ Cₛ^∞⟮I; G, W⟯ Tneg =
      ∑ x : {x // f x = x}, LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x) := by
    have heqW : eW.conj Tneg =
        ({ toFun := fun t x ↦ φW x (t (f x))
           map_add' := fun _ _ ↦ funext fun x ↦ map_add (φW x) _ _
           map_smul' := fun c _ ↦ funext fun x ↦ map_smul (φW x) c _ } :
          (∀ x, W x) →ₗ[ℝ] (∀ x, W x)) := by
      refine LinearMap.ext fun t ↦ funext fun x ↦ ?_
      exact hTneg (eW.symm t) x
    rw [← LinearMap.trace_conj' Tneg eW, heqW]
    exact trace_pullback_pi f φW
  rw [htrV, htrW, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdet : localLefschetzDet I f x = 1 := by
    rw [localLefschetzDet_def]
    let _ : Subsingleton (TangentSpace I x.1) := ‹Subsingleton E›
    have hid : (LinearMap.id - fixedPointDerivative I f x :
        TangentSpace I x.1 →ₗ[ℝ] TangentSpace I x.1) = LinearMap.id := Subsingleton.elim _ _
    rw [hid, LinearMap.det_id]
  rw [hdet, abs_one, div_one]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [IsManifold I ∞ M] in
private theorem contMDiffAt_finset_prod {ι : Type*} (s : Finset ι)
    {g : ι → M → ℝ} {x₀ : M} (hg : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (g i) x₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ∏ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffAt_const (c := (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Case 4 (`d = 0`, `0 < finrank ℝ E`)**: a zero-order elliptic operator is a fibrewise linear
isomorphism, hence a bijection on smooth sections (`ker = ⊥`, `coker = 0`), and the intertwining
relation conjugates the fixed-point fibre endomorphisms so each RHS term vanishes. -/
theorem atiyahBott_elliptic_of_order_zero
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 0)
    (hD : IsEllipticDifferentialOperator D) (hdim : 0 < Module.finrank ℝ E)
    (f : M → M) [Fintype {x // f x = x}]
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x))) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
          (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
            (mapsTo_range_of_comm hcomm)) =
        ∑ x : {x // f x = x},
          (LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) -
            LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x)) /
            |localLefschetzDet I f x| := by
  have hex_cov : ∀ x : M, ∃ ξ : TangentSpace I x →L[ℝ] ℝ, ξ ≠ 0 := fun x ↦ by
    let b := Module.finBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
    exact ⟨(b.coord i₀).toContinuousLinearMap, fun h0 ↦ by
      have h1 : (b.coord i₀) (b i₀) = 0 := DFunLike.congr_fun h0 (b i₀)
      simp at h1⟩
  let A : ∀ x : M, V x ≃ₗ[ℝ] W x := fun x ↦
    LinearEquiv.ofBijective
      (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint
        (hex_cov x).choose)
      ((isEllipticDifferentialOperator_iff D).mp hD x BoundarylessManifold.isInteriorPoint _
        (hex_cov x).choose_spec)
  have hDA : ∀ (s : Cₛ^∞⟮I; F, V⟯) (x : M), D.1 s x = A x (s x) := fun s x ↦
    (bundlePrincipalSymbol_zero I F V G W D x BoundarylessManifold.isInteriorPoint _ s).symm
  have hker_bot : LinearMap.ker D.1 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro s hs
    ext x
    apply (A x).injective
    change A x (s x) = A x 0
    rw [map_zero, ← hDA s x, LinearMap.mem_ker.mp hs]
    rfl
  have hrange_top : LinearMap.range D.1 = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro t
    let raw : ∀ x : M, V x := fun x ↦ (A x).symm (t x)
    have hsmooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (raw x)) := by
      intro x₀
      let eV := trivializationAt F V x₀
      let eW := trivializationAt G W x₀
      have hx₀V : x₀ ∈ eV.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      have hx₀W : x₀ ∈ eW.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      have hr : Module.finrank ℝ F = Module.finrank ℝ G := by
        have h1 := (eV.linearEquivAt ℝ x₀ hx₀V).finrank_eq
        have h2 := (eW.linearEquivAt ℝ x₀ hx₀W).finrank_eq
        have h3 := (A x₀).finrank_eq
        omega
      let bF := Module.finBasis ℝ F
      let bG := (Module.finBasis ℝ G).reindex (finCongr hr.symm)
      choose sF hsF using fun j : Fin (Module.finrank ℝ F) ↦
        exists_contMDiffSection_eq_symmL_nhds I (V := V) x₀ (bF j)
      let Mloc : M → Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
        fun x i j ↦ bG.repr (eW ⟨x, D.1 (sF j) x⟩).2 i
      have hMsmooth : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Mloc x i j) x₀ := fun i j ↦
        ((bG.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp x₀
          ((eW.contMDiffAt_section_iff hx₀W).mp ((D.1 (sF j)).contMDiff x₀))
      have hM_eq : ∀ᶠ x in 𝓝 x₀, ∀ v : F,
          (eW ⟨x, A x (eV.symmL ℝ x v)⟩).2 =
            ∑ i, (∑ j, Mloc x i j * bF.repr v j) • bG i := by
        have hsAll : ∀ᶠ x in 𝓝 x₀, ∀ j, sF j x = eV.symmL ℝ x (bF j) :=
          Filter.eventually_all.mpr hsF
        filter_upwards [eV.open_baseSet.mem_nhds hx₀V, eW.open_baseSet.mem_nhds hx₀W, hsAll] with
          x hxV hxW hxs v
        change eW.linearEquivAt ℝ x hxW (A x (eV.symmL ℝ x v)) = _
        conv_lhs => rw [← bF.sum_repr v]
        rw [map_sum, map_sum, map_sum]
        have hstep : ∀ j, eW.linearEquivAt ℝ x hxW (A x (eV.symmL ℝ x (bF.repr v j • bF j))) =
            ∑ i, (Mloc x i j * bF.repr v j) • bG i := fun j ↦ by
          rw [map_smul, map_smul, map_smul, ← hxs j, ← hDA (sF j) x]
          change bF.repr v j • (eW ⟨x, D.1 (sF j) x⟩).2 = _
          conv_lhs => rw [← bG.sum_repr (eW ⟨x, D.1 (sF j) x⟩).2]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_comm]
        simp_rw [hstep, Finset.sum_smul]
        rw [Finset.sum_comm]
      have hdet_ne : (Mloc x₀).det ≠ 0 := by
        intro hdet0
        obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        let v : F := ∑ j, c j • bF j
        have hv_repr : ∀ j, bF.repr v j = c j := fun j ↦ by
          simp [v, map_sum, map_smul, Finsupp.single_apply]
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply hc_ne
          funext j
          rw [← hv_repr j, hv0, map_zero, Finsupp.zero_apply]
          rfl
        have hAv0 : (eW ⟨x₀, A x₀ (eV.symmL ℝ x₀ v)⟩).2 = 0 := by
          rw [hM_eq.self_of_nhds v]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hci : ∑ j, Mloc x₀ i j * bF.repr v j = 0 := by
            simp_rw [hv_repr]
            have h1 := congrFun hc0 i
            simpa [Matrix.mulVec, dotProduct] using h1
          rw [hci, zero_smul]
        have hAv : A x₀ (eV.symmL ℝ x₀ v) = 0 := by
          apply (eW.linearEquivAt ℝ x₀ hx₀W).injective
          rw [map_zero]
          exact hAv0
        have hev0 : eV.symmL ℝ x₀ v = 0 := (A x₀).injective (hAv.trans (map_zero _).symm)
        apply hv_ne
        have h2 := congrArg (fun u ↦ eV.linearEquivAt ℝ x₀ hx₀V u) hev0
        rw [eV.symmL_apply hx₀V, ← eV.linearEquivAt_symm_apply (R := ℝ) x₀ hx₀V,
          LinearEquiv.apply_symm_apply, map_zero] at h2
        exact h2
      have hdet_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (Mloc x).det) x₀ := by
        simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        refine ContMDiffAt.sum fun σ _ ↦ ?_
        exact contMDiffAt_const.mul
          (contMDiffAt_finset_prod I Finset.univ fun i _ ↦ hMsmooth (σ i) i)
      have hadj_smooth : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (Mloc x).adjugate i j) x₀ := by
        intro i j
        simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        refine ContMDiffAt.sum fun σ _ ↦ contMDiffAt_const.mul
          (contMDiffAt_finset_prod I Finset.univ fun k _ ↦ ?_)
        by_cases hk : σ k = j
        · simp_rw [hk, Matrix.updateRow_self]; exact contMDiffAt_const
        · simp_rw [Matrix.updateRow_ne hk]; exact hMsmooth (σ k) k
      have hinv_smooth : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (Mloc x)⁻¹ i j) x₀ := fun i j ↦ by
        have hev : (fun x ↦ (Mloc x)⁻¹ i j) =ᶠ[𝓝 x₀]
            (fun x ↦ (Mloc x).det⁻¹ * (Mloc x).adjugate i j) := by
          filter_upwards [(hdet_smooth.continuousAt).eventually_ne hdet_ne] with x _
          rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
        have hdet_inv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (Mloc x).det⁻¹) x₀ :=
          (contDiffAt_inv (𝕜 := ℝ) hdet_ne).contMDiffAt.comp x₀ hdet_smooth
        exact (hdet_inv.mul (hadj_smooth i j)).congr_of_eventuallyEq hev
      have ht_smooth : ∀ k, ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun x ↦ bG.repr (eW ⟨x, t x⟩).2 k) x₀ := fun k ↦
        ((bG.coord k).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp x₀
          ((eW.contMDiffAt_section_iff hx₀W).mp (t.contMDiff x₀))
      rw [eV.contMDiffAt_section_iff hx₀V]
      have hraw_smooth : ContMDiffAt I 𝓘(ℝ, F) ∞
          (fun x ↦ ∑ j, (∑ k, (Mloc x)⁻¹ j k * bG.repr (eW ⟨x, t x⟩).2 k) • bF j) x₀ :=
        ContMDiffAt.sum fun j _ ↦
          (ContMDiffAt.sum fun k _ ↦ (hinv_smooth j k).mul (ht_smooth k)).smul contMDiffAt_const
      refine hraw_smooth.congr_of_eventuallyEq ?_
      filter_upwards [eV.open_baseSet.mem_nhds hx₀V, eW.open_baseSet.mem_nhds hx₀W,
        hM_eq, (hdet_smooth.continuousAt).eventually_ne hdet_ne] with x hxV hxW hMx hdetx
      let w : F := (eV ⟨x, raw x⟩).2
      have hAw : (eW ⟨x, A x (eV.symmL ℝ x w)⟩).2 = (eW ⟨x, t x⟩).2 := by
        have h1 : eV.symmL ℝ x w = raw x := by
          rw [eV.symmL_apply hxV, eV.symm_apply_apply_mk hxV]
        rw [h1]
        change (eW ⟨x, A x ((A x).symm (t x))⟩).2 = (eW ⟨x, t x⟩).2
        rw [LinearEquiv.apply_symm_apply]
      have hmul : Matrix.mulVec (Mloc x) (fun j ↦ bF.repr w j) =
          fun i ↦ bG.repr (eW ⟨x, t x⟩).2 i := by
        funext i
        have h2 := congrArg (fun u ↦ bG.repr u i) (hAw.symm.trans (hMx w))
        simpa [Matrix.mulVec, dotProduct, map_sum, map_smul, Finsupp.single_apply] using h2.symm
      have hvec : (fun j ↦ bF.repr w j) =
          Matrix.mulVec (Mloc x)⁻¹ (fun k ↦ bG.repr (eW ⟨x, t x⟩).2 k) := by
        rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetx),
          Matrix.one_mulVec]
      change w = ∑ j, (∑ k, (Mloc x)⁻¹ j k * bG.repr (eW ⟨x, t x⟩).2 k) • bF j
      conv_lhs => rw [← bF.sum_repr w]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hvec j
      simpa [Matrix.mulVec, dotProduct] using congrArg (· • bF j) hj
    refine ⟨⟨raw, hsmooth⟩, ?_⟩
    ext x
    rw [hDA]
    exact (A x).apply_symm_apply (t x)
  let _ : Subsingleton (LinearMap.ker D.1) := by
    rw [hker_bot]; exact inferInstance
  let _ : Subsingleton (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
    Submodule.Quotient.subsingleton_iff.mpr hrange_top
  refine ⟨inferInstance, inferInstance, ?_⟩
  have h1 : Tpos.restrict (mapsTo_ker_of_comm hcomm) = 0 := Subsingleton.elim _ _
  have h2 : Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
      (mapsTo_range_of_comm hcomm) = 0 := Subsingleton.elim _ _
  rw [h1, h2, map_zero, map_zero, sub_self]
  symm
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hconj : (A x.1).conj (fixedFiberEndo f φV x) = fixedFiberEndo f φW x := by
    refine LinearMap.ext fun w ↦ ?_
    let v : V x.1 := (A x.1).symm w
    obtain ⟨s, hs⟩ := exists_contMDiffSection_eq_at I (F := F) (V := V) x.1 v
    have hEq := congrArg (fun t : Cₛ^∞⟮I; G, W⟯ ↦ t x.1) (LinearMap.congr_fun hcomm s)
    simp only [LinearMap.comp_apply] at hEq
    rw [hTneg (D.1 s) x.1, hDA (Tpos s) x.1, hTpos s x.1] at hEq
    have hsfx : s (f x.1) = x.2.symm ▸ v := by
      have htr : ∀ {y : M} (hy : y = x.1), s y = hy.symm ▸ s x.1 := by rintro y rfl; rfl
      rw [htr x.2, hs]
    have hDsfx : D.1 s (f x.1) = x.2.symm ▸ w := by
      have htr : ∀ {y : M} (hy : y = x.1), D.1 s y = hy.symm ▸ D.1 s x.1 := by rintro y rfl; rfl
      rw [htr x.2, hDA s x.1, hs]
      exact congrArg (fun u ↦ x.2.symm ▸ u) ((A x.1).apply_symm_apply w)
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, fixedFiberEndo_apply, fixedFiberEndo_apply]
    change A x.1 (φV x.1 (x.2.symm ▸ v)) = φW x.1 (x.2.symm ▸ w)
    rw [← hsfx, ← hDsfx, hEq]
  have htr : LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) =
      LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x) := by
    rw [← hconj, LinearMap.trace_conj']
  rw [htr, sub_self, zero_div]

end DegenerateCases

end TauCeti
