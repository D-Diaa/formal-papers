module

public import PaperLib.AlgebraicTopology.MorseTheory.DiscreteVectorField.CellularComplex

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Chain Reductions, Homological Discrete Vector Fields, and Canonical (Co)Cycles

This module develops chain reductions between finite cellular chain complexes, homological discrete
vector fields (HDVFs) `X = (P, S, C)` over a field `F`, the associated chain reduction onto the
critical complex, the Betti number inequality and perfection criterion, the canonical cycle and
cocycle maps `z_q` and `z^q` with their uniqueness characterizations, and the equality of Betti and
co-Betti numbers over a field.

## Main declarations

* `PaperLib.AlgebraicTopology.CellularComplex.ChainReduction`: chain reduction `(f, g, h)` between
  two cellular chain complexes, inducing `homologyEquiv : K.Homology q ≃ₗ[F] L.Homology q` and,
  when perfect, `perfectHomologyEquiv` and `isHomologyBasis_of_isPerfect`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF`: homological discrete vector field
  `X = (P, S, C)` partitioning the cells of `K` with invertible restricted boundary blocks
  `∂_{S_{q+1}, P_q}`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.criticalComplex` and `HDVF.toReduction`: the
  reduced cellular chain complex `(Span C, d)` and its associated chain reduction.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.IsPerfect`, `HDVF.bettiNumber_le`,
  `HDVF.isPerfect_iff_bettiNumber_eq`, `HDVF.isHomologyBasis_of_isPerfect`: perfection
  characterization and induced homology bases.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.canonicalCycle` and `HDVF.canonicalCocycle`: the
  canonical cycle and cocycle maps `z_q = id - h_{q-1} ∂_q` and `z^q = id - h_q^* ∂_{q+1}^*`,
  with uniqueness theorems `HDVF.eq_canonicalCycle_of_isPerfect` and
  `HDVF.eq_canonicalCocycle_of_isPerfect`.

## References

* A. Gonzalez-Lorenzo, A. Bac, J.-L. Mari, and P. Real, *Allowing cycles in discrete Morse theory*,
  Topology and its Applications 228 (2017), 1–35, DOI `10.1016/j.topol.2017.05.008`.
* R. Forman, *Morse Theory for Cell Complexes*, Advances in Mathematics 134 (1998), 90–145,
  DOI `10.1006/aima.1997.1650`.
* J. Rubio and F. Sergeraert, *Constructive algebraic topology*, Bulletin des Sciences
  Mathématiques 126 (2002), 389–412, DOI `10.1016/s0007-4497(02)01119-3`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  DOI `10.1017/cbo9781139644136`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN `0-521-79540-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

namespace CellularComplex

variable {F : Type*} [Field F]

/-! ### 1. Chain Reductions -/

section ChainReductions

/-- Auxiliary shifted homotopy operator `h_{q-1} : K_{q-1} →ₗ[F] K_q`, equal to `0` in degree `0`
and `h q'` in degree `q' + 1`. -/
@[expose]
def shiftedHomotopy {K : CellularComplex F}
    (h : ∀ q : ℕ, K.Chain q →ₗ[F] K.Chain (q + 1)) :
    ∀ q : ℕ, K.Chain (q - 1) →ₗ[F] K.Chain q
  | 0 => 0
  | q' + 1 => h q'

@[simp]
lemma shiftedHomotopy_zero {K : CellularComplex F}
    (h : ∀ q : ℕ, K.Chain q →ₗ[F] K.Chain (q + 1)) :
    shiftedHomotopy h 0 = 0 := rfl

@[simp]
lemma shiftedHomotopy_succ {K : CellularComplex F}
    (h : ∀ q : ℕ, K.Chain q →ₗ[F] K.Chain (q + 1)) (q' : ℕ) :
    shiftedHomotopy h (q' + 1) = h q' := rfl

/-- Degree-`(q + 1)` boundary step `K_{q+1} →ₗ[F] K_q` with clean codomain `K.Chain q`. -/
@[expose]
def boundaryStep (K : CellularComplex F) (q : ℕ) : K.Chain (q + 1) →ₗ[F] K.Chain q :=
  K.boundary (q + 1)

@[simp]
lemma boundaryStep_eq (K : CellularComplex F) (q : ℕ) (x : K.Chain (q + 1)) :
    K.boundaryStep q x = K.boundary (q + 1) x := rfl

lemma boundary_comp_boundaryStep (K : CellularComplex F) (q : ℕ) (x : K.Chain (q + 1)) :
    K.boundary q (K.boundaryStep q x) = 0 :=
  LinearMap.congr_fun (K.boundary_comp_succ q) x

/-- A chain reduction `(f, g, h)` from `(K, ∂)` to `(L, d)` over `F`. -/
structure ChainReduction (K L : CellularComplex F) where
  /-- Projection chain map `f_q : K_q →ₗ[F] L_q`. -/
  f : ∀ q : ℕ, K.Chain q →ₗ[F] L.Chain q
  /-- Inclusion chain map `g_q : L_q →ₗ[F] K_q`. -/
  g : ∀ q : ℕ, L.Chain q →ₗ[F] K.Chain q
  /-- Chain homotopy `h_q : K_q →ₗ[F] K_{q+1}`. -/
  h : ∀ q : ℕ, K.Chain q →ₗ[F] K.Chain (q + 1)
  /-- `f` commutes with the boundary operators: `f_{q-1} ∘ ∂_q = d_q ∘ f_q`. -/
  f_comp_boundary : ∀ q : ℕ, (f (q - 1)).comp (K.boundary q) = (L.boundary q).comp (f q)
  /-- `g` commutes with the boundary operators: `∂_q ∘ g_q = g_{q-1} ∘ d_q`. -/
  boundary_comp_g : ∀ q : ℕ, (K.boundary q).comp (g q) = (g (q - 1)).comp (L.boundary q)
  /-- Annihilation condition `f_{q+1} ∘ h_q = 0`. -/
  f_comp_h : ∀ q : ℕ, (f (q + 1)).comp (h q) = 0
  /-- Annihilation condition `h_q ∘ g_q = 0`. -/
  h_comp_g : ∀ q : ℕ, (h q).comp (g q) = 0
  /-- Nilpotency condition `h_{q+1} ∘ h_q = 0`. -/
  h_comp_h : ∀ q : ℕ, (h (q + 1)).comp (h q) = 0
  /-- Section identity `f_q ∘ g_q = id_{L_q}`. -/
  f_comp_g : ∀ q : ℕ, (f q).comp (g q) = LinearMap.id
  /-- Chain homotopy identity `g_q ∘ f_q = id_{K_q} - ∂_{q+1} ∘ h_q - h_{q-1} ∘ ∂_q`. -/
  g_comp_f : ∀ q : ℕ,
    (g q).comp (f q) =
      LinearMap.id - (K.boundaryStep q).comp (h q) - (shiftedHomotopy h q).comp (K.boundary q)

namespace ChainReduction

variable {K L : CellularComplex F}

@[simp]
lemma f_boundary (R : ChainReduction K L) (q : ℕ) (x : K.Chain q) :
    R.f (q - 1) (K.boundary q x) = L.boundary q (R.f q x) :=
  LinearMap.congr_fun (R.f_comp_boundary q) x

@[simp]
lemma boundary_g (R : ChainReduction K L) (q : ℕ) (y : L.Chain q) :
    K.boundary q (R.g q y) = R.g (q - 1) (L.boundary q y) :=
  LinearMap.congr_fun (R.boundary_comp_g q) y

@[simp]
lemma f_h (R : ChainReduction K L) (q : ℕ) (x : K.Chain q) : R.f (q + 1) (R.h q x) = 0 :=
  LinearMap.congr_fun (R.f_comp_h q) x

@[simp]
lemma h_g (R : ChainReduction K L) (q : ℕ) (y : L.Chain q) : R.h q (R.g q y) = 0 :=
  LinearMap.congr_fun (R.h_comp_g q) y

@[simp]
lemma h_h (R : ChainReduction K L) (q : ℕ) (x : K.Chain q) : R.h (q + 1) (R.h q x) = 0 :=
  LinearMap.congr_fun (R.h_comp_h q) x

@[simp]
lemma f_g (R : ChainReduction K L) (q : ℕ) (y : L.Chain q) : R.f q (R.g q y) = y :=
  LinearMap.congr_fun (R.f_comp_g q) y

lemma g_f_apply (R : ChainReduction K L) (q : ℕ) (x : K.Chain q) :
    R.g q (R.f q x) =
      x - K.boundaryStep q (R.h q x) - shiftedHomotopy R.h q (K.boundary q x) :=
  LinearMap.congr_fun (R.g_comp_f q) x

/-- Linear map `H_q(K) →ₗ[F] H_q(L)` induced by `R.f`. -/
@[expose]
def homologyToFun (R : ChainReduction K L) (q : ℕ) : K.Homology q →ₗ[F] L.Homology q :=
  Submodule.mapQ _ _
    (((R.f q).comp (K.Cycles q).subtype).codRestrict (L.Cycles q) fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← R.f_boundary]
      have hx : K.boundary q x.1 = 0 := x.2
      rw [hx, map_zero])
    fun x hx ↦ by
      rw [Submodule.mem_comap, K.boundaries_def] at hx
      rw [Submodule.mem_comap, L.boundaries_def]
      rcases hx with ⟨y, hy⟩
      refine ⟨R.f (q + 1) y, ?_⟩
      change L.boundary (q + 1) (R.f (q + 1) y) = R.f q x.1
      rw [← R.f_boundary]
      exact congrArg (R.f q) hy

/-- Linear map `H_q(L) →ₗ[F] H_q(K)` induced by `R.g`. -/
@[expose]
def homologyInvFun (R : ChainReduction K L) (q : ℕ) : L.Homology q →ₗ[F] K.Homology q :=
  Submodule.mapQ _ _
    (((R.g q).comp (L.Cycles q).subtype).codRestrict (K.Cycles q) fun y ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, R.boundary_g]
      have hy : L.boundary q y.1 = 0 := y.2
      rw [hy, map_zero])
    fun y hy ↦ by
      rw [Submodule.mem_comap, L.boundaries_def] at hy
      rw [Submodule.mem_comap, K.boundaries_def]
      rcases hy with ⟨z, hz⟩
      refine ⟨R.g (q + 1) z, ?_⟩
      change K.boundary (q + 1) (R.g (q + 1) z) = R.g q y.1
      rw [R.boundary_g]
      exact congrArg (R.g q) hz

/-- Every chain reduction induces a canonical linear equivalence `H_q(K) ≃ₗ[F] H_q(L)`
in each degree `q`. -/
@[expose]
def homologyEquiv (R : ChainReduction K L) (q : ℕ) : K.Homology q ≃ₗ[F] L.Homology q where
  toLinearMap := R.homologyToFun q
  invFun := R.homologyInvFun q
  left_inv z := by
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap, K.boundaries_def]
      refine ⟨-R.h q x.1, ?_⟩
      change K.boundaryStep q (-R.h q x.1) = R.g q (R.f q x.1) - x.1
      have hx : K.boundary q x.1 = 0 := x.2
      have hgf := R.g_f_apply q x.1
      rw [hx, map_zero, sub_zero] at hgf
      rw [map_neg, hgf]
      abel
  right_inv z := by
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap, L.boundaries_def]
      refine ⟨0, ?_⟩
      change L.boundary (q + 1) 0 = R.f q (R.g q y.1) - y.1
      rw [map_zero, R.f_g, sub_self]

/-- A chain reduction `(f, g, h)` onto `(L, d)` is *perfect* iff `d = 0`. -/
@[expose]
def IsPerfect (_R : ChainReduction K L) : Prop :=
  ∀ q : ℕ, L.boundary q = 0

/-- For a perfect chain reduction, `H_q(K)` is canonically linearly equivalent to `L.Chain q`. -/
@[expose]
def perfectHomologyEquiv (R : ChainReduction K L) (hperf : R.IsPerfect) (q : ℕ) :
    K.Homology q ≃ₗ[F] L.Chain q :=
  (R.homologyEquiv q).trans
    (let eCyc : L.Cycles q ≃ₗ[F] L.Chain q :=
      { toFun := Subtype.val
        invFun := fun y ↦ ⟨y, by rw [LinearMap.mem_ker, hperf q, LinearMap.zero_apply]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hbot : (L.Boundaries q).comap (L.Cycles q).subtype = ⊥ := by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, L.boundaries_def, LinearMap.mem_range,
        hperf (q + 1), LinearMap.zero_apply, Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    (Submodule.Quotient.equiv _ ⊥ eCyc (by simp [hbot])).trans (Submodule.quotEquivOfEqBot ⊥ rfl))

@[simp]
lemma perfectHomologyEquiv_symm_apply (R : ChainReduction K L) (hperf : R.IsPerfect) (q : ℕ)
    (y : L.Chain q) :
    (R.perfectHomologyEquiv hperf q).symm y =
      K.homologyClass q (R.g q y) (by rw [R.boundary_g, hperf q, LinearMap.zero_apply, map_zero]) :=
  rfl

/-- For a perfect reduction `(f, g, h)` onto `(L, 0)`, the family `(g_q(γ))_{γ ∈ Cell_q(L)}` is a
`q`-homology basis of `K`. -/
theorem isHomologyBasis_of_isPerfect (R : ChainReduction K L) (hperf : R.IsPerfect) (q : ℕ) :
    K.IsHomologyBasis (fun γ : L.Cell q ↦ R.g q (Finsupp.single γ 1)) := by
  rw [K.isHomologyBasis_iff]
  have hg : ∀ γ : L.Cell q, K.boundary q (R.g q (Finsupp.single γ 1)) = 0 := fun γ ↦ by
    rw [R.boundary_g, hperf q, LinearMap.zero_apply, map_zero]
  refine ⟨hg, fun _ ↦ ?_⟩
  let b : Module.Basis (L.Cell q) F (K.Homology q) :=
    Finsupp.basisSingleOne.map (R.perfectHomologyEquiv hperf q).symm
  have hb : (fun γ ↦ K.homologyClass q (R.g q (Finsupp.single γ 1)) (hg γ)) = b := by
    ext γ
    simp [b]
  rw [hb]
  exact ⟨b.linearIndependent, b.span_eq⟩

end ChainReduction

end ChainReductions

/-! ### 2. Transpose Helper and Betti / Co-Betti Duality -/

section TransposeAndBetti

variable (K : CellularComplex F)

/-- Bilinear-pairing transpose `T^* : K_q →ₗ[F] K_p` of a linear map `T : K_p →ₗ[F] K_q`,
characterized by `K.pairing p (K.transposeMap T x) y = K.pairing q x (T y)`. -/
@[expose]
def transposeMap {p q : ℕ} (T : K.Chain p →ₗ[F] K.Chain q) :
    K.Chain q →ₗ[F] K.Chain p where
  toFun x := ∑ τ : K.Cell p, Finsupp.single τ (K.pairing q x (T (Finsupp.single τ 1)))
  map_add' x₁ x₂ := by
    simp only [map_add, LinearMap.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext τ
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply,
      Finset.sum_eq_single τ (fun σ _ hσ ↦ Finsupp.single_eq_of_ne hσ.symm)
        (fun h ↦ absurd (Finset.mem_univ τ) h),
      Finset.sum_eq_single τ (fun σ _ hσ ↦ Finsupp.single_eq_of_ne hσ.symm)
        (fun h ↦ absurd (Finset.mem_univ τ) h),
      Finsupp.single_eq_same, Finsupp.single_eq_same, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]

@[simp]
lemma pairing_transposeMap {p q : ℕ} (T : K.Chain p →ₗ[F] K.Chain q)
    (x : K.Chain q) (y : K.Chain p) :
    K.pairing p (K.transposeMap T x) y = K.pairing q x (T y) := by
  calc
    K.pairing p (K.transposeMap T x) y
      = ∑ τ : K.Cell p, y τ * K.pairing q x (T (Finsupp.single τ 1)) := by
          rw [K.pairing_def]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [transposeMap, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply,
            Finset.sum_eq_single τ (fun σ _ hσ ↦ Finsupp.single_eq_of_ne hσ.symm)
              (fun h ↦ absurd (Finset.mem_univ τ) h),
            Finsupp.single_eq_same, mul_comm]
    _ = ∑ τ : K.Cell p, K.pairing q x (y τ • T (Finsupp.single τ 1)) := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    _ = K.pairing q x (T (∑ τ : K.Cell p, y τ • Finsupp.single τ 1)) := by
          simp only [map_sum, map_smul]
    _ = K.pairing q x (T y) := by
          congr 2
          ext τ
          rw [Finsupp.finsetSum_apply,
            Finset.sum_eq_single τ (fun σ _ hσ ↦ by simp [Finsupp.single_eq_of_ne hσ.symm])
              (fun h ↦ absurd (Finset.mem_univ τ) h)]
          simp

@[simp]
lemma transposeMap_boundaryStep (q : ℕ) :
    K.transposeMap (K.boundaryStep q) = K.coboundary q := by
  apply LinearMap.ext
  intro x
  rw [← sub_eq_zero]
  apply K.eq_zero_of_forall_pairing_eq_zero
  intro y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, K.pairing_transposeMap, K.pairing_coboundary,
    boundaryStep_eq]

private def pairingEquivDual (q : ℕ) :
    K.Chain q ≃ₗ[F] Module.Dual F (K.Chain q) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦
        { toFun := fun y ↦ K.pairing q x y
          map_add' := fun y₁ y₂ ↦ map_add (K.pairing q x) y₁ y₂
          map_smul' := fun c y ↦ map_smul (K.pairing q x) c y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        rfl
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul, LinearMap.smul_apply]
        rfl }
    ⟨fun x₁ x₂ h ↦ by
      rw [← sub_eq_zero]
      apply K.eq_zero_of_forall_pairing_eq_zero
      intro y
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact LinearMap.congr_fun h y,
    fun φ ↦ ⟨∑ τ : K.Cell q, φ (Finsupp.single τ 1) • Finsupp.single τ 1,
      LinearMap.ext fun y ↦ by
        change K.pairing q (∑ τ : K.Cell q, φ (Finsupp.single τ 1) • Finsupp.single τ 1) y = φ y
        rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
        have hterm : ∀ σ : K.Cell q,
            K.pairing q (φ (Finsupp.single σ 1) • Finsupp.single σ 1) y =
              y σ * φ (Finsupp.single σ 1) := fun σ ↦ by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, K.pairing_single_left q σ y, mul_comm]
        rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
        have hy : y = ∑ σ : K.Cell q, y σ • Finsupp.single σ (1 : F) := by
          refine (Finsupp.univ_sum_single y).symm.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        conv_rhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_smul, smul_eq_mul]⟩⟩

private def cocyclesEquivDualQuotient (q : ℕ) :
    K.Cocycles q ≃ₗ[F] Module.Dual F (K.Chain q ⧸ K.Boundaries q) where
  toFun x := (K.Boundaries q).liftQ (K.pairing q x.1) fun y hy ↦ by
    rw [K.boundaries_def] at hy
    rcases hy with ⟨w, hw⟩
    have hx : K.coboundary q x.1 = 0 := x.2
    have hw' : K.boundary (q + 1) w = y := hw
    rw [LinearMap.mem_ker, ← hw', ← K.pairing_coboundary, hx, map_zero, LinearMap.zero_apply]
  map_add' x y := LinearMap.ext fun z ↦ Quotient.inductionOn z fun z ↦ by
    change K.pairing q (x.1 + y.1) z = K.pairing q x.1 z + K.pairing q y.1 z
    rw [map_add, LinearMap.add_apply]
  map_smul' c x := LinearMap.ext fun z ↦ Quotient.inductionOn z fun z ↦ by
    change K.pairing q (c • x.1) z = c • K.pairing q x.1 z
    rw [LinearMap.map_smul, LinearMap.smul_apply]
  invFun φ := ⟨(K.pairingEquivDual q).symm (φ.comp (K.Boundaries q).mkQ), by
    rw [LinearMap.mem_ker]
    apply K.eq_zero_of_forall_pairing_eq_zero
    intro w
    rw [K.pairing_coboundary]
    change (K.pairingEquivDual q ((K.pairingEquivDual q).symm (φ.comp (K.Boundaries q).mkQ)))
      (K.boundary (q + 1) w) = 0
    rw [(K.pairingEquivDual q).apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
    have hmk : (K.Boundaries q).mkQ (K.boundary (q + 1) w) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by rw [K.boundaries_def]; exact ⟨w, rfl⟩)
    change φ ((K.Boundaries q).mkQ (K.boundary (q + 1) w)) = 0
    rw [hmk, map_zero]⟩
  left_inv x := by
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply K.eq_zero_of_forall_pairing_eq_zero
    intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    change (K.pairingEquivDual q ((K.pairingEquivDual q).symm
      (((K.Boundaries q).liftQ (K.pairing q x.1) _).comp (K.Boundaries q).mkQ))) y =
      K.pairing q x.1 y
    rw [(K.pairingEquivDual q).apply_symm_apply]
    rfl
  right_inv φ := LinearMap.ext fun z ↦ Quotient.inductionOn z fun z ↦ by
    change (K.pairingEquivDual q ((K.pairingEquivDual q).symm (φ.comp (K.Boundaries q).mkQ))) z =
      φ ((K.Boundaries q).mkQ z)
    rw [(K.pairingEquivDual q).apply_symm_apply]
    rfl

private lemma finrank_cocycles_add_finrank_boundaries (q : ℕ) :
    Module.finrank F (K.Cocycles q) + Module.finrank F (K.Boundaries q) =
      Module.finrank F (K.Chain q) := by
  have h1 := (K.cocyclesEquivDualQuotient q).finrank_eq
  have h2 := Subspace.dual_finrank_eq (K := F) (V := K.Chain q ⧸ K.Boundaries q)
  have h3 := Submodule.finrank_quotient_add_finrank (K.Boundaries q)
  omega

/-- For every finite cellular complex `K` over a field `F`, `coBettiNumber q = bettiNumber q`. -/
theorem coBettiNumber_eq_bettiNumber (q : ℕ) :
    K.coBettiNumber q = K.bettiNumber q := by
  have h1 := K.finrank_cocycles_add_finrank_boundaries q
  have hq1 : Module.finrank F (K.Cohomology q) +
      Module.finrank F ((K.Coboundaries q).comap (K.Cocycles q).subtype) =
      Module.finrank F (K.Cocycles q) :=
    Submodule.finrank_quotient_add_finrank _
  have hcomap1 : ((K.Coboundaries q).comap (K.Cocycles q).subtype).map (K.Cocycles q).subtype =
      K.Coboundaries q :=
    Submodule.map_comap_eq_of_le (by
      rintro x hx
      simpa using K.coboundaries_le_cocycles q hx)
  have hfin1 : Module.finrank F ((K.Coboundaries q).comap (K.Cocycles q).subtype) =
      Module.finrank F (K.Coboundaries q) := by
    have hsub := ((K.Cocycles q).finrank_map_subtype_eq
      ((K.Coboundaries q).comap (K.Cocycles q).subtype)).symm
    rwa [hcomap1] at hsub
  have hq2 : Module.finrank F (K.Homology q) +
      Module.finrank F ((K.Boundaries q).comap (K.Cycles q).subtype) =
      Module.finrank F (K.Cycles q) :=
    Submodule.finrank_quotient_add_finrank _
  have hcomap2 : ((K.Boundaries q).comap (K.Cycles q).subtype).map (K.Cycles q).subtype =
      K.Boundaries q :=
    Submodule.map_comap_eq_of_le (by
      rintro x hx
      simpa using K.boundaries_le_cycles q hx)
  have hfin2 : Module.finrank F ((K.Boundaries q).comap (K.Cycles q).subtype) =
      Module.finrank F (K.Boundaries q) := by
    have hsub := ((K.Cycles q).finrank_map_subtype_eq
      ((K.Boundaries q).comap (K.Cycles q).subtype)).symm
    rwa [hcomap2] at hsub
  cases q with
  | zero =>
    have hfr0 : Module.finrank F (K.Coboundaries 0) = 0 := by rw [K.coboundaries_zero, finrank_bot]
    have hcyc0 : K.Cycles 0 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [LinearMap.mem_ker, K.boundary_zero, LinearMap.zero_apply]
    have hfc0 : Module.finrank F (K.Cycles 0) = Module.finrank F (K.Chain 0) := by
      rw [hcyc0, finrank_top]
    rw [K.coBettiNumber_def, K.bettiNumber_def]
    omega
  | succ q' =>
    have hrk_b : Module.finrank F (K.Boundaries q') +
        Module.finrank F (K.Cycles (q' + 1)) = Module.finrank F (K.Chain (q' + 1)) := by
      rw [K.boundaries_def]
      exact LinearMap.finrank_range_add_finrank_ker (K.boundaryStep q')
    have hrk_c : Module.finrank F (K.Coboundaries (q' + 1)) +
        Module.finrank F (K.Cocycles q') = Module.finrank F (K.Chain q') := by
      rw [K.coboundaries_succ]
      exact LinearMap.finrank_range_add_finrank_ker (K.coboundary q')
    have hpred := K.finrank_cocycles_add_finrank_boundaries q'
    have hnext := K.finrank_cocycles_add_finrank_boundaries (q' + 1)
    rw [K.coBettiNumber_def, K.bettiNumber_def]
    omega

end TransposeAndBetti

/-! ### 3. Homological Discrete Vector Fields (HDVFs) -/

section HDVF

variable (K : CellularComplex F)

/-- A homological discrete vector field (HDVF) on `K`: a partition `X = (P, S, C)` of the cells
in each dimension into primary (`P`), secondary (`S`), and critical (`C`) cells such that `S_0 = ∅`
and each restricted boundary block `∂_{S_{q+1}, P_q} : Span S_{q+1} →ₗ[F] Span P_q` is bijective. -/
structure HDVF where
  /-- Primary cells `P_q`. -/
  primary : ∀ q : ℕ, Finset (K.Cell q)
  /-- Secondary cells `S_q`. -/
  secondary : ∀ q : ℕ, Finset (K.Cell q)
  /-- Critical cells `C_q`. -/
  critical : ∀ q : ℕ, Finset (K.Cell q)
  /-- Primary and secondary cells are disjoint in each dimension. -/
  disjoint_ps : ∀ q : ℕ, Disjoint (primary q) (secondary q)
  /-- Primary and critical cells are disjoint in each dimension. -/
  disjoint_pc : ∀ q : ℕ, Disjoint (primary q) (critical q)
  /-- Secondary and critical cells are disjoint in each dimension. -/
  disjoint_sc : ∀ q : ℕ, Disjoint (secondary q) (critical q)
  /-- `(P_q, S_q, C_q)` covers all `q`-cells of `K`. -/
  union_eq_univ : ∀ q : ℕ, primary q ∪ secondary q ∪ critical q = Finset.univ
  /-- There are no secondary cells in degree `0`. -/
  secondary_zero : secondary 0 = ∅
  /-- Restricted boundary block `∂_{S_{q+1}, P_q}` is bijective in each dimension `q`. -/
  bijective_blockBoundary :
    ∀ q : ℕ, Function.Bijective (K.blockBoundaryDeg q (secondary (q + 1)) (primary q))

namespace HDVF

variable {K}

lemma disjoint_p_sc (X : HDVF K) (q : ℕ) :
    Disjoint (X.primary q) (X.secondary q ∪ X.critical q) :=
  Finset.disjoint_union_right.mpr ⟨X.disjoint_ps q, X.disjoint_pc q⟩

lemma disjoint_s_pc (X : HDVF K) (q : ℕ) :
    Disjoint (X.secondary q) (X.primary q ∪ X.critical q) :=
  Finset.disjoint_union_right.mpr ⟨(X.disjoint_ps q).symm, X.disjoint_sc q⟩

lemma disjoint_c_ps (X : HDVF K) (q : ℕ) :
    Disjoint (X.critical q) (X.primary q ∪ X.secondary q) :=
  Finset.disjoint_union_right.mpr ⟨(X.disjoint_pc q).symm, (X.disjoint_sc q).symm⟩

lemma union_p_sc (X : HDVF K) (q : ℕ) :
    X.primary q ∪ (X.secondary q ∪ X.critical q) = Finset.univ := by
  rw [← Finset.union_assoc]
  exact X.union_eq_univ q

/-- Inverse linear equivalence `H_q = (∂_{S_{q+1}, P_q})⁻¹ : Span P_q ≃ₗ[F] Span S_{q+1}`. -/
@[expose]
def blockInvEquiv (X : HDVF K) (q : ℕ) :
    K.spanCells (X.primary q) ≃ₗ[F] K.spanCells (X.secondary (q + 1)) :=
  (LinearEquiv.ofBijective _ (X.bijective_blockBoundary q)).symm

@[simp]
lemma blockBoundaryDeg_blockInvEquiv (X : HDVF K) (q : ℕ) (p : K.spanCells (X.primary q)) :
    K.blockBoundaryDeg q (X.secondary (q + 1)) (X.primary q) (X.blockInvEquiv q p) = p :=
  (LinearEquiv.ofBijective _ (X.bijective_blockBoundary q)).apply_symm_apply p

@[simp]
lemma blockInvEquiv_blockBoundaryDeg (X : HDVF K) (q : ℕ) (s : K.spanCells (X.secondary (q + 1))) :
    X.blockInvEquiv q (K.blockBoundaryDeg q (X.secondary (q + 1)) (X.primary q) s) = s :=
  (LinearEquiv.ofBijective _ (X.bijective_blockBoundary q)).symm_apply_apply s

/-- Ambient homotopy operator `h_q : K_q →ₗ[F] K_{q+1}` defined by
`h_q = i_{S_{q+1}} ∘ H_q ∘ j_{P_q}`. -/
@[expose]
def hMap (X : HDVF K) (q : ℕ) : K.Chain q →ₗ[F] K.Chain (q + 1) :=
  (K.inclCells (X.secondary (q + 1))).comp
    ((X.blockInvEquiv q).toLinearMap.comp (K.projCells (X.primary q)))

lemma hMap_def (X : HDVF K) (q : ℕ) :
    X.hMap q = (K.inclCells (X.secondary (q + 1))).comp
      ((X.blockInvEquiv q).toLinearMap.comp (K.projCells (X.primary q))) := rfl

/-- Ambient inclusion operator `g_q : Span C_q →ₗ[F] K_q` defined by
`g_q = i_{C_q} - h_{q-1} ∘ ∂_q ∘ i_{C_q}`. -/
@[expose]
def gMap (X : HDVF K) (q : ℕ) : K.spanCells (X.critical q) →ₗ[F] K.Chain q :=
  K.inclCells (X.critical q) -
    (shiftedHomotopy X.hMap q).comp ((K.boundary q).comp (K.inclCells (X.critical q)))

lemma gMap_def (X : HDVF K) (q : ℕ) :
    X.gMap q = K.inclCells (X.critical q) -
      (shiftedHomotopy X.hMap q).comp ((K.boundary q).comp (K.inclCells (X.critical q))) := rfl

/-- Ambient projection operator `f_q : K_q →ₗ[F] Span C_q` defined by
`f_q = j_{C_q} - j_{C_q} ∘ ∂_{q+1} ∘ h_q`. -/
@[expose]
def fMap (X : HDVF K) (q : ℕ) : K.Chain q →ₗ[F] K.spanCells (X.critical q) :=
  K.projCells (X.critical q) -
    (K.projCells (X.critical q)).comp ((K.boundaryStep q).comp (X.hMap q))

lemma fMap_def (X : HDVF K) (q : ℕ) :
    X.fMap q = K.projCells (X.critical q) -
      (K.projCells (X.critical q)).comp ((K.boundaryStep q).comp (X.hMap q)) := rfl

/-- Reduced boundary operator `d_q : Span C_q →ₗ[F] Span C_{q-1}` defined by
`d_q = j_{C_{q-1}} ∘ ∂_q ∘ g_q`. -/
@[expose]
def reducedBoundary (X : HDVF K) (q : ℕ) :
    K.spanCells (X.critical q) →ₗ[F] K.spanCells (X.critical (q - 1)) :=
  (K.projCells (X.critical (q - 1))).comp ((K.boundary q).comp (X.gMap q))

lemma reducedBoundary_def (X : HDVF K) (q : ℕ) :
    X.reducedBoundary q =
      (K.projCells (X.critical (q - 1))).comp ((K.boundary q).comp (X.gMap q)) := rfl

lemma hMap_mem_spanCells (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.hMap q x ∈ K.spanCells (X.secondary (q + 1)) :=
  (X.blockInvEquiv q (K.projCells (X.primary q) x)).2

lemma shiftedHomotopy_hMap_mem_spanCells (X : HDVF K) (q : ℕ) (x : K.Chain (q - 1)) :
    shiftedHomotopy X.hMap q x ∈ K.spanCells (X.secondary q) := by
  cases q with
  | zero =>
    rw [shiftedHomotopy_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ q' =>
    exact X.hMap_mem_spanCells q' x

@[simp]
lemma projCells_P_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    K.projCells (X.primary (q + 1)) (X.hMap q x) = 0 :=
  K.projCells_eq_zero_of_disjoint (X.disjoint_ps (q + 1)) (X.hMap_mem_spanCells q x)

@[simp]
lemma projCells_C_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    K.projCells (X.critical (q + 1)) (X.hMap q x) = 0 :=
  K.projCells_eq_zero_of_disjoint (X.disjoint_sc (q + 1)).symm (X.hMap_mem_spanCells q x)

lemma hMap_eq_zero_of_projCells_eq_zero (X : HDVF K) {q : ℕ} {x : K.Chain q}
    (hx : K.projCells (X.primary q) x = 0) : X.hMap q x = 0 := by
  simp [hMap, hx]

@[simp]
lemma hMap_comp_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.hMap (q + 1) (X.hMap q x) = 0 :=
  X.hMap_eq_zero_of_projCells_eq_zero (X.projCells_P_hMap q x)

@[simp]
lemma fMap_comp_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.fMap (q + 1) (X.hMap q x) = 0 := by
  simp [fMap, X.projCells_C_hMap q x, X.hMap_comp_hMap q x]

lemma projCells_P_boundaryStep_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    K.projCells (X.primary q) (K.boundaryStep q (X.hMap q x)) = K.projCells (X.primary q) x := by
  change K.blockBoundaryDeg q (X.secondary (q + 1)) (X.primary q)
    (X.blockInvEquiv q (K.projCells (X.primary q) x)) = _
  exact X.blockBoundaryDeg_blockInvEquiv q _

lemma hMap_boundaryStep_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.hMap q (K.boundaryStep q (X.hMap q x)) = X.hMap q x := by
  change K.inclCells (X.secondary (q + 1))
    (X.blockInvEquiv q (K.projCells (X.primary q) (K.boundaryStep q (X.hMap q x)))) = _
  rw [X.projCells_P_boundaryStep_hMap]
  rfl

@[simp]
lemma projCells_P_gMap (X : HDVF K) (q : ℕ) (c : K.spanCells (X.critical q)) :
    K.projCells (X.primary q) (X.gMap q c) = 0 := by
  rw [gMap, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 : K.projCells (X.primary q) (K.inclCells (X.critical q) c) = 0 :=
    K.projCells_eq_zero_of_disjoint (A := X.primary q) (B := X.critical q)
      (X.disjoint_pc q) c.2
  have h2 : K.projCells (X.primary q)
      (shiftedHomotopy X.hMap q (K.boundary q (K.inclCells (X.critical q) c))) = 0 :=
    K.projCells_eq_zero_of_disjoint (X.disjoint_ps q)
      (X.shiftedHomotopy_hMap_mem_spanCells q _)
  rw [h1, h2, sub_zero]

@[simp]
lemma hMap_comp_gMap (X : HDVF K) (q : ℕ) (c : K.spanCells (X.critical q)) :
    X.hMap q (X.gMap q c) = 0 :=
  X.hMap_eq_zero_of_projCells_eq_zero (X.projCells_P_gMap q c)

@[simp]
lemma fMap_comp_gMap (X : HDVF K) (q : ℕ) (c : K.spanCells (X.critical q)) :
    X.fMap q (X.gMap q c) = c := by
  rw [fMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, X.hMap_comp_gMap,
    map_zero, map_zero, sub_zero]
  rw [gMap, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, K.projCells_inclCells]
  have h2 : K.projCells (X.critical q)
      (shiftedHomotopy X.hMap q (K.boundary q (K.inclCells (X.critical q) c))) = 0 :=
    K.projCells_eq_zero_of_disjoint (X.disjoint_sc q).symm
      (X.shiftedHomotopy_hMap_mem_spanCells q _)
  change c - K.projCells (X.critical q)
    (shiftedHomotopy X.hMap q (K.boundary q (K.inclCells (X.critical q) c))) = c
  rw [h2, sub_zero]

@[simp]
lemma projCells_P_boundary_gMap (X : HDVF K) (q : ℕ) (c : K.spanCells (X.critical q)) :
    K.projCells (X.primary (q - 1)) (K.boundary q (X.gMap q c)) = 0 := by
  cases q with
  | zero =>
    rw [K.boundary_zero, LinearMap.zero_apply, map_zero]
  | succ q' =>
    rw [gMap, LinearMap.sub_apply, map_sub, map_sub, LinearMap.comp_apply, LinearMap.comp_apply,
      shiftedHomotopy_succ]
    change K.projCells (X.primary q') (K.boundaryStep q' (K.inclCells (X.critical (q' + 1)) c)) -
        K.projCells (X.primary q')
          (K.boundaryStep q'
            (X.hMap q' (K.boundaryStep q' (K.inclCells (X.critical (q' + 1)) c)))) = 0
    rw [X.projCells_P_boundaryStep_hMap, sub_self]

lemma eq_zero_of_mem_S_of_projCells_P_boundary (X : HDVF K) {q : ℕ} {x : K.Chain q}
    (hxS : x ∈ K.spanCells (X.secondary q))
    (hxP : K.projCells (X.primary (q - 1)) (K.boundary q x) = 0) :
    x = 0 := by
  cases q with
  | zero =>
    rw [X.secondary_zero, K.spanCells_empty, Submodule.mem_bot] at hxS
    exact hxS
  | succ q' =>
    have hinj : Function.Injective
        (K.blockBoundaryDeg q' (X.secondary (q' + 1)) (X.primary q')) :=
      (X.bijective_blockBoundary q').injective
    have h0 : K.blockBoundaryDeg q' (X.secondary (q' + 1)) (X.primary q') ⟨x, hxS⟩ = 0 := hxP
    have hxsub : (⟨x, hxS⟩ : K.spanCells (X.secondary (q' + 1))) = 0 :=
      hinj (h0.trans (map_zero _).symm)
    exact congrArg Subtype.val hxsub

lemma eq_zero_of_projCells_eq_zero (X : HDVF K) {q : ℕ} {x : K.Chain q}
    (hxP : K.projCells (X.primary q) x = 0)
    (hxC : K.projCells (X.critical q) x = 0)
    (hxPb : K.projCells (X.primary (q - 1)) (K.boundary q x) = 0) :
    x = 0 := by
  apply X.eq_zero_of_mem_S_of_projCells_P_boundary _ hxPb
  rw [K.mem_spanCells_iff]
  intro τ hτ
  have huniv : τ ∈ X.primary q ∪ X.secondary q ∪ X.critical q := by
    rw [X.union_eq_univ]
    exact Finset.mem_univ τ
  rcases Finset.mem_union.mp huniv with hps | hC
  · rcases Finset.mem_union.mp hps with hP | hS
    · exfalso
      have h0 : (x : K.Chain q) τ = 0 := by
        have h := congrArg (fun u : K.spanCells (X.primary q) ↦ (u.1 : K.Chain q) τ) hxP
        simpa [K.coe_projCells_apply, hP] using h
      exact (Finsupp.mem_support_iff.mp hτ) h0
    · exact hS
  · exfalso
    have h0 : (x : K.Chain q) τ = 0 := by
      have h := congrArg (fun u : K.spanCells (X.critical q) ↦ (u.1 : K.Chain q) τ) hxC
      simpa [K.coe_projCells_apply, hC] using h
    exact (Finsupp.mem_support_iff.mp hτ) h0

/-- `X.gMap` intertwines the ambient boundary `K.boundary` with `X.reducedBoundary`. -/
theorem boundary_gMap_eq (X : HDVF K) (q : ℕ) (c : K.spanCells (X.critical q)) :
    K.boundary q (X.gMap q c) = X.gMap (q - 1) (X.reducedBoundary q c) := by
  rw [← sub_eq_zero]
  apply X.eq_zero_of_projCells_eq_zero
  · rw [map_sub, X.projCells_P_boundary_gMap, X.projCells_P_gMap, sub_zero]
  · rw [map_sub]
    change X.reducedBoundary q c -
      K.projCells (X.critical (q - 1)) (X.gMap (q - 1) (X.reducedBoundary q c)) = 0
    have hg : K.projCells (X.critical (q - 1)) (X.gMap (q - 1) (X.reducedBoundary q c)) =
        X.reducedBoundary q c := by
      rw [gMap, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, K.projCells_inclCells,
        LinearMap.comp_apply]
      have h2 : K.projCells (X.critical (q - 1))
          (shiftedHomotopy X.hMap (q - 1)
            (K.boundary (q - 1) (K.inclCells (X.critical (q - 1)) (X.reducedBoundary q c)))) = 0 :=
        K.projCells_eq_zero_of_disjoint (X.disjoint_sc (q - 1)).symm
          (X.shiftedHomotopy_hMap_mem_spanCells (q - 1) _)
      change X.reducedBoundary q c - K.projCells (X.critical (q - 1))
        (shiftedHomotopy X.hMap (q - 1)
          (K.boundary (q - 1) (K.inclCells (X.critical (q - 1)) (X.reducedBoundary q c)))) =
        X.reducedBoundary q c
      rw [h2, sub_zero]
    rw [hg, sub_self]
  · rw [map_sub, map_sub]
    have hbb : K.boundary (q - 1) (K.boundary q (X.gMap q c)) = 0 := by
      cases q with
      | zero => simp [K.boundary_zero]
      | succ q' => exact K.boundary_comp_boundaryStep q' (X.gMap (q' + 1) c)
    rw [hbb, map_zero, zero_sub, neg_eq_zero]
    exact X.projCells_P_boundary_gMap (q - 1) (X.reducedBoundary q c)

/-- Chain homotopy decomposition `g_q ∘ f_q + ∂_{q+1} ∘ h_q + h_{q-1} ∘ ∂_q = id` for an HDVF. -/
theorem gMap_fMap_add_boundaryStep_hMap (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.gMap q (X.fMap q x) + K.boundaryStep q (X.hMap q x) +
      shiftedHomotopy X.hMap q (K.boundary q x) = x := by
  symm
  rw [← sub_eq_zero]
  apply X.eq_zero_of_projCells_eq_zero
  · rw [map_sub, map_add, map_add, X.projCells_P_gMap, zero_add,
      X.projCells_P_boundaryStep_hMap,
      K.projCells_eq_zero_of_disjoint (X.disjoint_ps q) (X.shiftedHomotopy_hMap_mem_spanCells q _),
      add_zero, sub_self]
  · rw [map_sub, map_add, map_add]
    have hCg : K.projCells (X.critical q) (X.gMap q (X.fMap q x)) = X.fMap q x := by
      rw [gMap, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, K.projCells_inclCells,
        LinearMap.comp_apply]
      have h2 : K.projCells (X.critical q)
          (shiftedHomotopy X.hMap q
            (K.boundary q (K.inclCells (X.critical q) (X.fMap q x)))) = 0 :=
        K.projCells_eq_zero_of_disjoint (X.disjoint_sc q).symm
          (X.shiftedHomotopy_hMap_mem_spanCells q _)
      change X.fMap q x - K.projCells (X.critical q)
        (shiftedHomotopy X.hMap q
          (K.boundary q (K.inclCells (X.critical q) (X.fMap q x)))) = X.fMap q x
      rw [h2, sub_zero]
    have hCh : K.projCells (X.critical q) (shiftedHomotopy X.hMap q (K.boundary q x)) = 0 :=
      K.projCells_eq_zero_of_disjoint (X.disjoint_sc q).symm
        (X.shiftedHomotopy_hMap_mem_spanCells q _)
    rw [hCg, hCh, add_zero]
    change K.projCells (X.critical q) x -
      (K.projCells (X.critical q) x -
        K.projCells (X.critical q) (K.boundaryStep q (X.hMap q x)) +
        K.projCells (X.critical q) (K.boundaryStep q (X.hMap q x))) = 0
    rw [sub_add_cancel, sub_self]
  · have hu : K.projCells (X.primary (q - 1))
        (K.boundary q (X.gMap q (X.fMap q x) + K.boundaryStep q (X.hMap q x) +
          shiftedHomotopy X.hMap q (K.boundary q x))) =
        K.projCells (X.primary (q - 1))
          (K.boundary q (shiftedHomotopy X.hMap q (K.boundary q x))) := by
      rw [map_add (K.boundary q), map_add (K.boundary q), X.boundary_gMap_eq,
        K.boundary_comp_boundaryStep, add_zero, map_add, X.projCells_P_gMap, zero_add]
    have hsh : K.projCells (X.primary (q - 1))
        (K.boundary q (shiftedHomotopy X.hMap q (K.boundary q x))) =
        K.projCells (X.primary (q - 1)) (K.boundary q x) := by
      cases q with
      | zero =>
        rw [shiftedHomotopy_zero, LinearMap.zero_apply, map_zero, map_zero, K.boundary_zero,
          LinearMap.zero_apply, map_zero]
      | succ q' =>
        rw [shiftedHomotopy_succ]
        change K.projCells (X.primary q')
          (K.boundaryStep q' (X.hMap q' (K.boundaryStep q' x))) =
          K.projCells (X.primary q') (K.boundaryStep q' x)
        exact X.projCells_P_boundaryStep_hMap q' (K.boundaryStep q' x)
    rw [map_sub, map_sub, hu, hsh, sub_self]

/-- `X.fMap` intertwines `K.boundary` with `X.reducedBoundary`. -/
theorem reducedBoundary_fMap_eq (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.reducedBoundary q (X.fMap q x) = X.fMap (q - 1) (K.boundary q x) := by
  have h := congrArg (fun u ↦ X.fMap (q - 1) (K.boundary q u))
    (X.gMap_fMap_add_boundaryStep_hMap q x)
  rw [map_add, map_add, map_add, map_add, X.boundary_gMap_eq, X.fMap_comp_gMap,
    K.boundary_comp_boundaryStep q (X.hMap q x), map_zero, add_zero] at h
  have hzero : X.fMap (q - 1) (K.boundary q (shiftedHomotopy X.hMap q (K.boundary q x))) = 0 := by
    cases q with
    | zero =>
      rw [shiftedHomotopy_zero, LinearMap.zero_apply, map_zero, map_zero]
    | succ q' =>
      rw [shiftedHomotopy_succ]
      change X.fMap q' (K.boundaryStep q' (X.hMap q' (K.boundaryStep q' x))) = 0
      rw [fMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        X.hMap_boundaryStep_hMap, sub_self]
  rwa [hzero, add_zero] at h

/-- Canonical linear equivalence `(X.critical q →₀ F) ≃ₗ[F] K.spanCells (X.critical q)`. -/
@[expose]
def criticalChainEquiv (X : HDVF K) (q : ℕ) :
    (X.critical q →₀ F) ≃ₗ[F] K.spanCells (X.critical q) :=
  (Finsupp.supportedEquivFinsupp (X.critical q : Set (K.Cell q))).symm

@[simp]
lemma criticalChainEquiv_single (X : HDVF K) (q : ℕ) (γ : X.critical q) (a : F) :
    (X.criticalChainEquiv q (Finsupp.single γ a) : K.Chain q) = Finsupp.single γ.1 a := by
  have hmem : Finsupp.single γ.1 a ∈ K.spanCells (X.critical q) :=
    K.single_mem_spanCells γ.2 a
  have hsub : X.criticalChainEquiv q (Finsupp.single γ a) = ⟨Finsupp.single γ.1 a, hmem⟩ := by
    apply (X.criticalChainEquiv q).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext σ
    change (Finsupp.single γ a) σ = (Finsupp.single γ.1 a) σ.1
    by_cases h : γ = σ
    · subst h
      simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h),
        Finsupp.single_eq_of_ne (fun heq ↦ h (Subtype.ext heq.symm))]
  exact congrArg Subtype.val hsub

/-- Dimension-graded partial order on `Σ q, X.critical q` (`a ≤ b ↔ a = b ∨ a.1 < b.1`). -/
@[expose, instance_reducible]
def criticalFaceOrder (X : HDVF K) : PartialOrder (Σ q : ℕ, X.critical q) where
  le a b := a = b ∨ a.1 < b.1
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · omega

/-- Degree-`(q + 1)` reduced boundary operator `Span C_{q+1} →ₗ[F] Span C_q`. -/
@[expose]
def reducedBoundaryStep (X : HDVF K) (q : ℕ) :
    K.spanCells (X.critical (q + 1)) →ₗ[F] K.spanCells (X.critical q) :=
  X.reducedBoundary (q + 1)

/-- Graded boundary operator on the critical complex `X.criticalComplex`. -/
@[expose]
def criticalBoundaryFun (X : HDVF K) :
    ∀ q : ℕ, (X.critical q →₀ F) →ₗ[F] (X.critical (q - 1) →₀ F)
  | 0 => 0
  | q' + 1 =>
    (X.criticalChainEquiv q').symm.toLinearMap.comp
      ((X.reducedBoundaryStep q').comp (X.criticalChainEquiv (q' + 1)).toLinearMap)

lemma criticalBoundaryFun_succ (X : HDVF K) (q' : ℕ) (c : X.critical (q' + 1) →₀ F) :
    X.criticalBoundaryFun (q' + 1) c =
      (X.criticalChainEquiv q').symm
        (X.reducedBoundaryStep q' (X.criticalChainEquiv (q' + 1) c)) := rfl

lemma criticalBoundaryFun_comp_succ (X : HDVF K) (q : ℕ) :
    (X.criticalBoundaryFun q).comp (X.criticalBoundaryFun (q + 1)) = 0 := by
  cases q with
  | zero =>
    apply LinearMap.ext
    intro c
    rfl
  | succ q' =>
    apply LinearMap.ext
    intro c
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [X.criticalBoundaryFun_succ (q' + 1), X.criticalBoundaryFun_succ q',
      LinearEquiv.apply_symm_apply, ← (X.criticalChainEquiv q').symm.map_zero]
    congr 1
    let c2 := X.criticalChainEquiv (q' + 2) c
    let z := X.reducedBoundaryStep (q' + 1) c2
    have h1 : X.reducedBoundaryStep q' z =
        X.fMap q' (K.boundary (q' + 1) (X.gMap (q' + 1) z)) := by
      have hred := X.reducedBoundary_fMap_eq (q' + 1) (X.gMap (q' + 1) z)
      rw [X.fMap_comp_gMap] at hred
      exact hred
    have h2 : K.boundary (q' + 1) (X.gMap (q' + 1) z) =
        X.gMap q' (X.reducedBoundary (q' + 1) z) :=
      X.boundary_gMap_eq (q' + 1) z
    have h3 : X.reducedBoundary (q' + 1) z = 0 := by
      have ha : X.reducedBoundary (q' + 2) c2 =
          X.fMap (q' + 1) (K.boundary (q' + 2) (X.gMap (q' + 2) c2)) := by
        have hr := X.reducedBoundary_fMap_eq (q' + 2) (X.gMap (q' + 2) c2)
        rw [X.fMap_comp_gMap] at hr
        exact hr
      change X.reducedBoundary (q' + 1) (X.reducedBoundary (q' + 2) c2) = 0
      rw [ha, X.reducedBoundary_fMap_eq]
      have hbb := K.boundary_comp_boundaryStep (q' + 1) (X.gMap (q' + 2) c2)
      change X.fMap q' (K.boundary (q' + 1)
        (K.boundaryStep (q' + 1) (X.gMap (q' + 2) c2))) = 0
      rw [hbb, map_zero]
    rw [h1, h2, h3, map_zero, map_zero]

/-- Reduced cellular chain complex `(Span C, d)` on the critical cells of an HDVF `X`. -/
@[expose]
def criticalComplex (X : HDVF K) : CellularComplex F where
  dimBound := K.dimBound
  Cell q := X.critical q
  instFintypeCell _ := inferInstance
  instDecidableEqCell _ := inferInstance
  isEmpty_cell_of_gt {q} hgt := ⟨fun γ ↦ (K.isEmpty_cell_of_gt hgt).false γ.1⟩
  boundary := X.criticalBoundaryFun
  boundary_zero := rfl
  boundary_comp_succ := X.criticalBoundaryFun_comp_succ
  faceOrder := X.criticalFaceOrder
  dim_le_of_faceLE {x y} hle := by
    rcases hle with rfl | hlt
    · exact le_rfl
    · exact hlt.le
  eq_of_faceLE_of_dim_eq {q} τ σ hle := by
    rcases hle with heq | hlt
    · exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    · exact absurd hlt (lt_irrefl q)
  faceLE_of_mem_support_boundary {q} _ _ _ := Or.inr (Nat.lt_succ_self q)

/-- Canonical bijection between cells of `X.criticalComplex` and `X.critical q`. -/
@[expose]
def criticalComplexCellEquiv (X : HDVF K) (q : ℕ) :
    X.criticalComplex.Cell q ≃ X.critical q :=
  Equiv.refl _

/-- Canonical linear equivalence between chains of `X.criticalComplex` and
`K.spanCells (X.critical q)`. -/
@[expose]
def criticalComplexChainEquiv (X : HDVF K) (q : ℕ) :
    X.criticalComplex.Chain q ≃ₗ[F] K.spanCells (X.critical q) :=
  X.criticalChainEquiv q

@[simp]
lemma criticalComplexChainEquiv_single (X : HDVF K) (q : ℕ)
    (γ : X.criticalComplex.Cell q) (a : F) :
    (X.criticalComplexChainEquiv q (Finsupp.single γ a) : K.Chain q) =
      Finsupp.single (X.criticalComplexCellEquiv q γ).1 a :=
  X.criticalChainEquiv_single q γ a

private lemma criticalComplex_boundary_eq (X : HDVF K) (q : ℕ) (c : X.criticalComplex.Chain q) :
    (X.criticalComplex.boundary q c : X.criticalComplex.Chain (q - 1)) =
      (X.criticalComplexChainEquiv (q - 1)).symm
        (X.reducedBoundary q (X.criticalComplexChainEquiv q c)) := by
  cases q with
  | zero =>
    rw [X.criticalComplex.boundary_zero, LinearMap.zero_apply,
      ← map_zero (X.criticalComplexChainEquiv (0 - 1)).symm]
    congr 1
    ext τ
    simp [reducedBoundary, K.boundary_zero]
  | succ q' =>
    rfl

/-- Canonical chain reduction `(f, g, h)` from `(K, ∂)` to `X.criticalComplex`. -/
@[expose]
def toReduction (X : HDVF K) : ChainReduction K X.criticalComplex where
  f q := (X.criticalComplexChainEquiv q).symm.toLinearMap.comp (X.fMap q)
  g q := (X.gMap q).comp (X.criticalComplexChainEquiv q).toLinearMap
  h := X.hMap
  f_comp_boundary q := by
    apply LinearMap.ext
    intro x
    change (X.criticalComplexChainEquiv (q - 1)).symm (X.fMap (q - 1) (K.boundary q x)) =
      X.criticalComplex.boundary q ((X.criticalComplexChainEquiv q).symm (X.fMap q x))
    rw [X.criticalComplex_boundary_eq, LinearEquiv.apply_symm_apply, X.reducedBoundary_fMap_eq]
  boundary_comp_g q := by
    apply LinearMap.ext
    intro y
    change K.boundary q (X.gMap q (X.criticalComplexChainEquiv q y)) =
      X.gMap (q - 1) (X.criticalComplexChainEquiv (q - 1) (X.criticalComplex.boundary q y))
    rw [X.criticalComplex_boundary_eq, LinearEquiv.apply_symm_apply, X.boundary_gMap_eq]
  f_comp_h q := by
    apply LinearMap.ext
    intro x
    change (X.criticalComplexChainEquiv (q + 1)).symm (X.fMap (q + 1) (X.hMap q x)) = 0
    rw [X.fMap_comp_hMap, map_zero]
  h_comp_g q := by
    apply LinearMap.ext
    intro y
    change X.hMap q (X.gMap q (X.criticalComplexChainEquiv q y)) = 0
    exact X.hMap_comp_gMap q _
  h_comp_h q := by
    apply LinearMap.ext
    intro x
    exact X.hMap_comp_hMap q x
  f_comp_g q := by
    apply LinearMap.ext
    intro y
    change (X.criticalComplexChainEquiv q).symm
      (X.fMap q (X.gMap q (X.criticalComplexChainEquiv q y))) = y
    rw [X.fMap_comp_gMap, LinearEquiv.symm_apply_apply]
  g_comp_f q := by
    apply LinearMap.ext
    intro x
    change X.gMap q (X.criticalComplexChainEquiv q
      ((X.criticalComplexChainEquiv q).symm (X.fMap q x))) =
      x - K.boundaryStep q (X.hMap q x) - shiftedHomotopy X.hMap q (K.boundary q x)
    rw [LinearEquiv.apply_symm_apply, sub_sub]
    have h := X.gMap_fMap_add_boundaryStep_hMap q x
    rw [add_assoc] at h
    exact eq_sub_of_add_eq h

/-- An HDVF `X = (P, S, C)` is *perfect* iff its reduced differential `d = 0`. -/
@[expose]
def IsPerfect (X : HDVF K) : Prop :=
  ∀ q : ℕ, X.reducedBoundary q = 0

lemma isPerfect_iff_toReduction_isPerfect (X : HDVF K) :
    X.IsPerfect ↔ X.toReduction.IsPerfect := by
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · apply LinearMap.ext
    intro c
    change X.criticalComplex.boundary q c = 0
    rw [X.criticalComplex_boundary_eq, h q, LinearMap.zero_apply, map_zero]
  · apply LinearMap.ext
    intro c
    have hq := LinearMap.congr_fun (h q) ((X.criticalComplexChainEquiv q).symm c)
    change X.criticalComplex.boundary q ((X.criticalComplexChainEquiv q).symm c) = 0 at hq
    rw [X.criticalComplex_boundary_eq, LinearEquiv.apply_symm_apply,
      EmbeddingLike.map_eq_zero_iff] at hq
    exact hq

/-- In any HDVF `X = (P, S, C)`, the `q`-th Betti number is at most the number of critical
`q`-cells: `β_q(K) ≤ |C_q|`. -/
theorem bettiNumber_le (X : HDVF K) (q : ℕ) : K.bettiNumber q ≤ (X.critical q).card := by
  rw [K.bettiNumber_def, (X.toReduction.homologyEquiv q).finrank_eq]
  have hq : Module.finrank F (X.criticalComplex.Homology q) +
      Module.finrank F
        ((X.criticalComplex.Boundaries q).comap (X.criticalComplex.Cycles q).subtype) =
      Module.finrank F (X.criticalComplex.Cycles q) :=
    Submodule.finrank_quotient_add_finrank _
  have hle2 : Module.finrank F (X.criticalComplex.Cycles q) ≤
      Module.finrank F (X.criticalComplex.Chain q) :=
    Submodule.finrank_le _
  have hfin : Module.finrank F (X.criticalComplex.Chain q) = (X.critical q).card := by
    rw [(X.criticalComplexChainEquiv q).finrank_eq, (X.criticalChainEquiv q).symm.finrank_eq,
      Module.finrank_eq_card_basis Finsupp.basisSingleOne]
    exact Fintype.card_coe (X.critical q)
  omega

/-- An HDVF `X = (P, S, C)` is perfect iff `β_q(K) = |C_q|` in every dimension `q`. -/
theorem isPerfect_iff_bettiNumber_eq (X : HDVF K) :
    X.IsPerfect ↔ ∀ q : ℕ, K.bettiNumber q = (X.critical q).card := by
  rw [X.isPerfect_iff_toReduction_isPerfect]
  refine ⟨fun hperf q ↦ ?_, fun heq q ↦ ?_⟩
  · rw [K.bettiNumber_def, (X.toReduction.perfectHomologyEquiv hperf q).finrank_eq,
      (X.criticalComplexChainEquiv q).finrank_eq, (X.criticalChainEquiv q).symm.finrank_eq,
      Module.finrank_eq_card_basis Finsupp.basisSingleOne]
    exact Fintype.card_coe (X.critical q)
  · have hq0 := heq q
    rw [K.bettiNumber_def, (X.toReduction.homologyEquiv q).finrank_eq] at hq0
    have hquot : Module.finrank F (X.criticalComplex.Homology q) +
        Module.finrank F
          ((X.criticalComplex.Boundaries q).comap (X.criticalComplex.Cycles q).subtype) =
        Module.finrank F (X.criticalComplex.Cycles q) :=
      Submodule.finrank_quotient_add_finrank _
    have hrk : Module.finrank F (LinearMap.range (X.criticalComplex.boundary q)) +
        Module.finrank F (LinearMap.ker (X.criticalComplex.boundary q)) =
        Module.finrank F (X.criticalComplex.Chain q) :=
      LinearMap.finrank_range_add_finrank_ker (X.criticalComplex.boundary q)
    have hchain : Module.finrank F (X.criticalComplex.Chain q) = (X.critical q).card := by
      rw [(X.criticalComplexChainEquiv q).finrank_eq, (X.criticalChainEquiv q).symm.finrank_eq,
        Module.finrank_eq_card_basis Finsupp.basisSingleOne]
      exact Fintype.card_coe (X.critical q)
    have hrange0 : Module.finrank F (LinearMap.range (X.criticalComplex.boundary q)) = 0 := by
      change _ + Module.finrank F (X.criticalComplex.Cycles q) = _ at hrk
      omega
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hrange0
    exact hrange0

/-- Homology generator `g_q(γ) ∈ K_q` associated to a critical `q`-cell `γ ∈ C_q`. -/
@[expose]
def generator (X : HDVF K) (q : ℕ) (γ : X.critical q) : K.Chain q :=
  X.gMap q (X.criticalChainEquiv q (Finsupp.single γ 1))

lemma generator_def (X : HDVF K) (q : ℕ) (γ : X.critical q) :
    X.generator q γ = X.gMap q (X.criticalChainEquiv q (Finsupp.single γ 1)) :=
  rfl

end HDVF

/-- Reindexing a `q`-homology basis along a bijection preserves `IsHomologyBasis`. -/
lemma isHomologyBasis_comp_equiv {K : CellularComplex F} {q : ℕ} {ι ι' : Type*}
    {g : ι → K.Chain q} (hg : K.IsHomologyBasis g) (e : ι' ≃ ι) :
    K.IsHomologyBasis (g ∘ e) := by
  rw [K.isHomologyBasis_iff] at hg ⊢
  rcases hg with ⟨hc, h⟩
  rcases h hc with ⟨hli, hsp⟩
  refine ⟨fun i' ↦ hc (e i'), fun _ ↦ ⟨hli.comp e e.injective, ?_⟩⟩
  have hrange : (Set.range fun i' ↦ K.homologyClass q ((g ∘ e) i') (hc (e i'))) =
      Set.range fun i ↦ K.homologyClass q (g i) (hc i) := by
    ext z
    exact ⟨fun ⟨i', hi'⟩ ↦ ⟨e i', hi'⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simp [hi]⟩⟩
  rw [hrange, hsp]

namespace HDVF

variable {K : CellularComplex F}

/-- In a perfect HDVF, `(g_q(γ))_{γ ∈ C_q}` is a `q`-homology basis of `K`. -/
theorem isHomologyBasis_of_isPerfect (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ) :
    K.IsHomologyBasis (X.generator q) := by
  have hred : K.IsHomologyBasis
      (fun γ : X.criticalComplex.Cell q ↦ X.toReduction.g q (Finsupp.single γ 1)) :=
    X.toReduction.isHomologyBasis_of_isPerfect
      (X.isPerfect_iff_toReduction_isPerfect.mp hperf) q
  exact K.isHomologyBasis_comp_equiv hred (X.criticalComplexCellEquiv q).symm

/-! ### 4. Canonical Cycle and Cocycle Maps -/

/-- Canonical cycle map `z_q = id_{K_q} - h_{q-1} ∘ ∂_q : K_q →ₗ[F] K_q`. -/
@[expose]
def canonicalCycle (X : HDVF K) (q : ℕ) : K.Chain q →ₗ[F] K.Chain q :=
  LinearMap.id - (shiftedHomotopy X.hMap q).comp (K.boundary q)

lemma canonicalCycle_apply (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.canonicalCycle q x = x - shiftedHomotopy X.hMap q (K.boundary q x) :=
  rfl

lemma canonicalCycle_sub_mem_secondary (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.canonicalCycle q x - x ∈ K.spanCells (X.secondary q) := by
  rw [canonicalCycle_apply, sub_sub_cancel_left]
  exact Submodule.neg_mem _ (X.shiftedHomotopy_hMap_mem_spanCells q _)

lemma canonicalCycle_eq_g_add_boundaryStep (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.canonicalCycle q x = X.gMap q (X.fMap q x) + K.boundaryStep q (X.hMap q x) := by
  rw [canonicalCycle_apply]
  have h := X.gMap_fMap_add_boundaryStep_hMap q x
  exact (eq_sub_of_add_eq h).symm

lemma canonicalCycle_mem_cycles (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ) (x : K.Chain q) :
    X.canonicalCycle q x ∈ K.Cycles q := by
  rw [LinearMap.mem_ker, X.canonicalCycle_eq_g_add_boundaryStep, map_add, X.boundary_gMap_eq,
    hperf q, LinearMap.zero_apply, map_zero, zero_add, K.boundary_comp_boundaryStep]

/-- Uniqueness of the canonical cycle (`lem:dvf-canonical-cycle` part 1):
in a perfect HDVF, `(x + Span S_q) ∩ ker ∂_q = {z_q(x)}`. -/
theorem eq_canonicalCycle_of_isPerfect (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ) {x y : K.Chain q}
    (hyS : y - x ∈ K.spanCells (X.secondary q)) (hyZ : y ∈ K.Cycles q) :
    y = X.canonicalCycle q x := by
  symm
  rw [← sub_eq_zero]
  apply X.eq_zero_of_mem_S_of_projCells_P_boundary
  · have hsub : X.canonicalCycle q x - y = (X.canonicalCycle q x - x) - (y - x) := by
      abel
    rw [hsub]
    exact Submodule.sub_mem _ (X.canonicalCycle_sub_mem_secondary q x) hyS
  · have hz := X.canonicalCycle_mem_cycles hperf q x
    rw [LinearMap.mem_ker] at hz hyZ
    rw [map_sub, hz, hyZ, sub_self, map_zero]

@[simp]
lemma canonicalCycle_eq_gMap (X : HDVF K) (q : ℕ) (c : K.spanCells (X.critical q)) :
    X.canonicalCycle q (c : K.Chain q) = X.gMap q c :=
  rfl

@[simp]
lemma canonicalCycle_eq_generator (X : HDVF K) (q : ℕ) (γ : X.critical q) :
    X.canonicalCycle q (Finsupp.single γ.1 1) = X.generator q γ := by
  rw [generator_def, ← X.canonicalCycle_eq_gMap, X.criticalChainEquiv_single]

lemma canonicalCycle_eq_zero_of_mem_secondary (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ)
    {s : K.Chain q} (hs : s ∈ K.spanCells (X.secondary q)) :
    X.canonicalCycle q s = 0 := by
  symm
  apply X.eq_canonicalCycle_of_isPerfect hperf q
  · rw [zero_sub]
    exact Submodule.neg_mem _ hs
  · exact Submodule.zero_mem _

/-- Adjoint homotopy operator `h_q^* : K_{q+1} →ₗ[F] K_q`. -/
@[expose]
def hDualMap (X : HDVF K) (q : ℕ) : K.Chain (q + 1) →ₗ[F] K.Chain q :=
  K.transposeMap (X.hMap q)

lemma hDualMap_def (X : HDVF K) (q : ℕ) :
    X.hDualMap q = K.transposeMap (X.hMap q) := rfl

lemma hDualMap_mem_primary (X : HDVF K) (q : ℕ) (u : K.Chain (q + 1)) :
    X.hDualMap q u ∈ K.spanCells (X.primary q) := by
  rw [K.mem_spanCells_iff]
  intro τ hτ
  by_contra hnot
  have hp0 : K.projCells (X.primary q) (Finsupp.single τ 1) = 0 := by
    ext σ
    rw [K.coe_projCells_apply, Submodule.coe_zero, Finsupp.zero_apply]
    split_ifs with hσ
    · exact Finsupp.single_eq_of_ne fun heq ↦ hnot (heq ▸ hσ)
    · rfl
  have hh0 : X.hMap q (Finsupp.single τ 1) = 0 := X.hMap_eq_zero_of_projCells_eq_zero hp0
  have hval : X.hDualMap q u τ = 0 := by
    rw [← K.pairing_single_right q (X.hDualMap q u) τ, hDualMap, K.pairing_transposeMap, hh0,
      map_zero]
  exact (Finsupp.mem_support_iff.mp hτ) hval

/-- Canonical cocycle map `z^q = id_{K^q} - h_q^* ∘ ∂_{q+1}^* : K_q →ₗ[F] K_q`. -/
@[expose]
def canonicalCocycle (X : HDVF K) (q : ℕ) : K.Chain q →ₗ[F] K.Chain q :=
  LinearMap.id - (X.hDualMap q).comp (K.coboundary q)

lemma canonicalCocycle_apply (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.canonicalCocycle q x = x - X.hDualMap q (K.coboundary q x) :=
  rfl

lemma canonicalCocycle_sub_mem_primary (X : HDVF K) (q : ℕ) (x : K.Chain q) :
    X.canonicalCocycle q x - x ∈ K.spanCells (X.primary q) := by
  rw [canonicalCocycle_apply, sub_sub_cancel_left]
  exact Submodule.neg_mem _ (X.hDualMap_mem_primary q _)

lemma canonicalCocycle_mem_cocycles (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ) (x : K.Chain q) :
    X.canonicalCocycle q x ∈ K.Cocycles q := by
  rw [LinearMap.mem_ker]
  apply K.eq_zero_of_forall_pairing_eq_zero
  intro w
  rw [K.pairing_coboundary, canonicalCocycle_apply, ← K.boundaryStep_eq q w]
  have hsub : K.pairing q (x - X.hDualMap q (K.coboundary q x)) (K.boundaryStep q w) =
      K.pairing q x (K.boundaryStep q w) -
        K.pairing q (X.hDualMap q (K.coboundary q x)) (K.boundaryStep q w) := by
    rw [map_sub, LinearMap.sub_apply]
  rw [hsub, sub_eq_zero]
  have hleft : K.pairing q x (K.boundaryStep q w) = K.pairing (q + 1) (K.coboundary q x) w := by
    rw [boundaryStep_eq, K.pairing_coboundary]
  have hright : K.pairing q (X.hDualMap q (K.coboundary q x)) (K.boundaryStep q w) =
      K.pairing (q + 1) (K.coboundary q x) (X.hMap q (K.boundary (q + 1) w)) := by
    rw [← K.boundaryStep_eq q w]
    exact K.pairing_transposeMap (X.hMap q) (K.coboundary q x) (K.boundaryStep q w)
  rw [hleft, hright]
  have hw := X.gMap_fMap_add_boundaryStep_hMap (q + 1) w
  rw [shiftedHomotopy_succ] at hw
  conv_lhs => rw [← hw]
  rw [map_add, map_add]
  have h1 : K.pairing (q + 1) (K.coboundary q x) (X.gMap (q + 1) (X.fMap (q + 1) w)) = 0 := by
    rw [K.pairing_coboundary, X.boundary_gMap_eq, hperf (q + 1), LinearMap.zero_apply,
      map_zero, map_zero]
  have h2 : K.pairing (q + 1) (K.coboundary q x)
      (K.boundaryStep (q + 1) (X.hMap (q + 1) w)) = 0 := by
    rw [boundaryStep_eq, ← K.pairing_coboundary, K.coboundary_coboundary_apply, map_zero,
      LinearMap.zero_apply]
  rw [h1, h2, zero_add, zero_add]

lemma eq_zero_of_mem_P_of_projCells_S_coboundary (X : HDVF K) {q : ℕ} {y : K.Chain q}
    (hyP : y ∈ K.spanCells (X.primary q))
    (hyS : K.projCells (X.secondary (q + 1)) (K.coboundary q y) = 0) :
    y = 0 := by
  ext τ
  rw [Finsupp.zero_apply]
  by_cases hτ : τ ∈ X.primary q
  · let p : K.spanCells (X.primary q) := ⟨Finsupp.single τ 1, K.single_mem_spanCells hτ 1⟩
    let s : K.spanCells (X.secondary (q + 1)) := X.blockInvEquiv q p
    have hproj : K.projCells (X.primary q) (Finsupp.single τ 1 - K.boundaryStep q s) = 0 := by
      rw [map_sub]
      have h1 : K.projCells (X.primary q) (Finsupp.single τ 1) = p := by
        apply Subtype.ext
        ext σ
        rw [K.coe_projCells_apply]
        split_ifs with hσ
        · rfl
        · exact (Finsupp.single_eq_of_ne (by rintro rfl; exact hσ hτ)).symm
      have h2 : K.projCells (X.primary q) (K.boundaryStep q s) =
          K.blockBoundaryDeg q (X.secondary (q + 1)) (X.primary q) s := rfl
      rw [h1, h2, X.blockBoundaryDeg_blockInvEquiv q p, sub_self]
    have hdisj : Finsupp.single τ 1 - K.boundaryStep q (s : K.Chain (q + 1)) ∈
        K.spanCells (X.secondary q ∪ X.critical q) := by
      rw [K.mem_spanCells_iff]
      intro σ hσ
      have huniv : σ ∈ X.primary q ∪ (X.secondary q ∪ X.critical q) := by
        rw [X.union_p_sc]
        exact Finset.mem_univ σ
      rcases Finset.mem_union.mp huniv with hσP | hσSC
      · exfalso
        have h0 : ((Finsupp.single τ (1 : F) - K.boundaryStep q (s : K.Chain (q + 1))) :
            K.Chain q) σ = 0 := by
          have h := congrArg (fun u : K.spanCells (X.primary q) ↦ (u.1 : K.Chain q) σ) hproj
          simpa [K.coe_projCells_apply, hσP] using h
        exact (Finsupp.mem_support_iff.mp hσ) h0
      · exact hσSC
    have hpair1 : K.pairing q y (Finsupp.single τ 1 - K.boundaryStep q s) = 0 :=
      K.pairing_eq_zero_of_disjoint (X.disjoint_p_sc q) hyP hdisj
    have hcobSC : K.coboundary q y ∈
        K.spanCells (X.primary (q + 1) ∪ X.critical (q + 1)) := by
      rw [K.mem_spanCells_iff]
      intro σ hσ
      have huniv : σ ∈ X.primary (q + 1) ∪ X.secondary (q + 1) ∪ X.critical (q + 1) := by
        rw [X.union_eq_univ]
        exact Finset.mem_univ σ
      rcases Finset.mem_union.mp huniv with hps | hC
      · rcases Finset.mem_union.mp hps with hP | hS
        · exact Finset.mem_union_left _ hP
        · exfalso
          have h0 : K.coboundary q y σ = 0 := by
            have h := congrArg
              (fun u : K.spanCells (X.secondary (q + 1)) ↦ (u.1 : K.Chain (q + 1)) σ) hyS
            simpa [K.coe_projCells_apply, hS] using h
          exact (Finsupp.mem_support_iff.mp hσ) h0
      · exact Finset.mem_union_right _ hC
    have hpair2 : K.pairing q y (K.boundaryStep q s) = 0 := by
      rw [boundaryStep_eq, ← K.pairing_coboundary]
      exact K.pairing_eq_zero_of_disjoint (X.disjoint_s_pc (q + 1)).symm hcobSC s.2
    rw [← K.pairing_single_right q y τ]
    have hdecomp : Finsupp.single τ (1 : F) =
        (Finsupp.single τ 1 - K.boundaryStep q s) + K.boundaryStep q s :=
      (sub_add_cancel _ _).symm
    rw [hdecomp, map_add, hpair1, hpair2, add_zero]
  · exact Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp hyP h)

/-- Uniqueness of the canonical cocycle (`lem:dvf-canonical-cycle` part 2):
in a perfect HDVF, `(x + Span P_q) ∩ ker ∂_{q+1}^* = {z^q(x)}`. -/
theorem eq_canonicalCocycle_of_isPerfect (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ)
    {x y : K.Chain q} (hyP : y - x ∈ K.spanCells (X.primary q)) (hyZ : y ∈ K.Cocycles q) :
    y = X.canonicalCocycle q x := by
  symm
  rw [← sub_eq_zero]
  apply X.eq_zero_of_mem_P_of_projCells_S_coboundary
  · have hsub : X.canonicalCocycle q x - y = (X.canonicalCocycle q x - x) - (y - x) := by
      abel
    rw [hsub]
    exact Submodule.sub_mem _ (X.canonicalCocycle_sub_mem_primary q x) hyP
  · have hz := X.canonicalCocycle_mem_cocycles hperf q x
    rw [LinearMap.mem_ker] at hz hyZ
    rw [map_sub, hz, hyZ, sub_self, map_zero]

lemma canonicalCocycle_eq_zero_of_mem_primary (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ)
    {p : K.Chain q} (hp : p ∈ K.spanCells (X.primary q)) :
    X.canonicalCocycle q p = 0 := by
  symm
  apply X.eq_canonicalCocycle_of_isPerfect hperf q
  · rw [zero_sub]
    exact Submodule.neg_mem _ hp
  · exact Submodule.zero_mem _

end HDVF

end HDVF

end CellularComplex

end PaperLib.AlgebraicTopology
