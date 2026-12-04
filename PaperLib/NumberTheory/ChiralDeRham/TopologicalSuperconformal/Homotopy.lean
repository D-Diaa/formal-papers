module

public import PaperLib.NumberTheory.ChiralDeRham.TopologicalSuperconformal.Basic
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Conformal Homotopy Pairs and the MSV Weight-Zero Quasi-Isomorphism

This module develops conformal-weight graded homotopy complexes and the global Malikov–Schechtman–
Vaintrob (MSV) contracting homotopy and weight-zero cohomology isomorphism:

1. **Conformal homotopy pairs (`Superalgebra.IsConformalHomotopyPair`)**: internally `ℕ`-graded
   homotopy pairs `(dCh, G₀)` preserving every conformal-weight piece `𝒲 n` with `dCh² = 0` and
   `dCh ∘ G₀ + G₀ ∘ dCh = n • id` on `𝒲 n`, together with the canonical bridge from
   `TopologicalSuperconformalAlgebra`.
2. **Weight restrictions and unit-weight exactness**: `weightZeroProj`, `dChWeight`, `G₀Weight`,
   intertwining with `(𝒲 n).subtype` and `weightZeroProj`, and `exact_on_weight_of_isUnit` showing
   that every weight `n` whose scalar image `(n : R)` is a unit in `R` is acyclic.
3. **Global MSV contracting homotopy and quasi-isomorphism**: over any commutative `ℚ`-algebra `R`,
   the global contracting homotopy `msvHomotopy 𝒲 G₀` satisfies
   `dCh ∘ₗ msvHomotopy 𝒲 G₀ + msvHomotopy 𝒲 G₀ ∘ₗ dCh = id - (𝒲 0).subtype ∘ₗ weightZeroProj 𝒲`,
   inducing the canonical `R`-linear cohomology equivalence
   `msvCohomologyLinearEquiv : endCohomology (dChWeight 𝒲 dCh 0) ≃ₗ[R] endCohomology dCh`.

## Main declarations

- `Superalgebra.IsConformalHomotopyPair`, `Superalgebra.isConformalHomotopyPair_iff`,
  `Superalgebra.TopologicalSuperconformalAlgebra.isConformalHomotopyPair`: conformal homotopy pairs
  and bridge from topological `N = 2` superconformal mode algebras.
- `Superalgebra.weightZeroProj`, `Superalgebra.dChWeight`, `Superalgebra.G₀Weight`,
  `Superalgebra.G₀Weight_def`, `Superalgebra.coe_G₀Weight_of_mem`,
  `Superalgebra.exact_on_weight_of_isUnit`,
  `Superalgebra.subsingleton_endCohomology_dChWeight_of_isUnit`,
  `Superalgebra.dChWeight_comp_G₀Weight_add`: weight projections, restricted operators, and
  unit-weight exactness.
- `Superalgebra.msvHomotopy`, `Superalgebra.exact_on_succ_weight`,
  `Superalgebra.subsingleton_endCohomology_dChWeight_succ`,
  `Superalgebra.dCh_comp_msvHomotopy_add`, `Superalgebra.msvCohomologyLinearEquiv`: global MSV
  contracting homotopy and weight-zero cohomology isomorphism over `[Algebra ℚ R]`.
-/

@[expose] public section

open scoped DirectSum

namespace Superalgebra

/-! ### Conformal-weight graded homotopy pairs and unit-weight exactness -/

/-- A pair `(dCh, G₀)` of `R`-linear endomorphisms on an internally `ℕ`-graded `R`-module
`(V, 𝒲)` forms a conformal homotopy pair if both preserve every weight piece `𝒲 n`, `dCh` squares
to zero, and `dCh ∘ G₀ + G₀ ∘ dCh` acts on `𝒲 n` as scalar multiplication by `(n : R)`. -/
class IsConformalHomotopyPair {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲] (dCh G₀ : V →ₗ[R] V) : Prop where
  /-- The differential `dCh` preserves every conformal-weight submodule `𝒲 n`. -/
  dCh_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → dCh v ∈ 𝒲 n
  /-- The homotopy operator `G₀` preserves every conformal-weight submodule `𝒲 n`. -/
  G₀_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → G₀ v ∈ 𝒲 n
  /-- Square-zero law `dCh ∘ₗ dCh = 0`. -/
  dCh_sq : dCh ∘ₗ dCh = 0
  /-- Weight-`n` anticommutator identity `dCh (G₀ v) + G₀ (dCh v) = (n : R) • v` for `v ∈ 𝒲 n`. -/
  anticomm_on_weight : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → dCh (G₀ v) + G₀ (dCh v) = (n : R) • v

/-- Characterization of `IsConformalHomotopyPair` by its four concrete operator conditions. -/
theorem isConformalHomotopyPair_iff {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {𝒲 : ℕ → Submodule R V} [DirectSum.Decomposition 𝒲] {dCh G₀ : V →ₗ[R] V} :
    IsConformalHomotopyPair 𝒲 dCh G₀ ↔
      (∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → dCh v ∈ 𝒲 n) ∧
        (∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → G₀ v ∈ 𝒲 n) ∧
          dCh ∘ₗ dCh = 0 ∧
            (∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → dCh (G₀ v) + G₀ (dCh v) = (n : R) • v) :=
  ⟨fun h ↦ ⟨h.dCh_mem, h.G₀_mem, h.dCh_sq, h.anticomm_on_weight⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Over any commutative ring `R`, if `A : TopologicalSuperconformalAlgebra R V` preserves every
weight piece `𝒲 n` under `A.Q 0` and `A.G 0` and `A.L 0` acts as `(n : R) • v` on `𝒲 n`, then
`(A.Q 0, A.G 0)` forms a conformal homotopy pair on `(V, 𝒲)`. -/
theorem TopologicalSuperconformalAlgebra.isConformalHomotopyPair
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A : TopologicalSuperconformalAlgebra R V)
    (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]
    (hQ : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → A.Q 0 v ∈ 𝒲 n)
    (hG : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → A.G 0 v ∈ 𝒲 n)
    (hL : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → A.L 0 v = (n : R) • v) :
    IsConformalHomotopyPair 𝒲 (A.Q 0) (A.G 0) where
  dCh_mem := hQ
  G₀_mem := hG
  dCh_sq := A.Q_sq 0
  anticomm_on_weight n {v} hv := by
    change (A.Q 0 * A.G 0 + A.G 0 * A.Q 0) v = (n : R) • v
    rw [A.anticomm_Q_zero_G_zero, hL n hv]

section WeightRestrictions
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
variable (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]

/-- Canonical `R`-linear projection `V →ₗ[R] 𝒲 0` onto the weight-`0` submodule. -/
def weightZeroProj : V →ₗ[R] 𝒲 0 :=
  (DFinsupp.lapply 0).comp (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap

/-- Definitional unfolding of `Superalgebra.weightZeroProj`. -/
theorem weightZeroProj_def :
    weightZeroProj 𝒲 =
      (DFinsupp.lapply 0).comp (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap := rfl

/-- Underlying value of `weightZeroProj 𝒲 v` in `V`. -/
@[simp, grind =] theorem coe_weightZeroProj_apply (v : V) :
    (weightZeroProj 𝒲 v : V) = (DirectSum.decompose 𝒲 v 0 : V) := rfl

/-- On a weight-`0` element `v ∈ 𝒲 0`, `weightZeroProj 𝒲 v = ⟨v, hv⟩`. -/
theorem weightZeroProj_of_mem_zero {v : V} (hv : v ∈ 𝒲 0) :
    weightZeroProj 𝒲 v = ⟨v, hv⟩ :=
  Subtype.ext (DirectSum.decompose_of_mem_same 𝒲 hv)

/-- `weightZeroProj 𝒲` fixes every element of the weight-`0` submodule `𝒲 0`. -/
@[simp, grind =] theorem weightZeroProj_coe (x : 𝒲 0) :
    weightZeroProj 𝒲 (x : V) = x := weightZeroProj_of_mem_zero 𝒲 x.2

/-- Retraction identity `weightZeroProj 𝒲 ∘ₗ (𝒲 0).subtype = id` on `𝒲 0`. -/
theorem weightZeroProj_comp_subtype : weightZeroProj 𝒲 ∘ₗ (𝒲 0).subtype = LinearMap.id :=
  LinearMap.ext (weightZeroProj_coe 𝒲)

/-- On any positive-weight element `v ∈ 𝒲 (n + 1)`, `weightZeroProj 𝒲 v = 0`. -/
theorem weightZeroProj_of_mem_succ (n : ℕ) {v : V} (hv : v ∈ 𝒲 (n + 1)) :
    weightZeroProj 𝒲 v = 0 :=
  Subtype.ext (DirectSum.decompose_of_mem_ne 𝒲 hv (Nat.succ_ne_zero n))

/-- Weight-`n` restriction `𝒲 n →ₗ[R] 𝒲 n` of `dCh : V →ₗ[R] V` via `decomposeLinearEquiv 𝒲`. -/
def dChWeight (dCh : V →ₗ[R] V) (n : ℕ) : 𝒲 n →ₗ[R] 𝒲 n :=
  ((DFinsupp.lapply n).comp (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap).comp
    (dCh.comp (𝒲 n).subtype)

/-- Definitional unfolding of `Superalgebra.dChWeight`. -/
theorem dChWeight_def (dCh : V →ₗ[R] V) (n : ℕ) :
    dChWeight 𝒲 dCh n =
      ((DFinsupp.lapply n).comp (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap).comp
        (dCh.comp (𝒲 n).subtype) := rfl

/-- Underlying value of `dChWeight 𝒲 dCh n x` in `V`. -/
@[simp, grind =] theorem coe_dChWeight_apply (dCh : V →ₗ[R] V) (n : ℕ) (x : 𝒲 n) :
    (dChWeight 𝒲 dCh n x : V) = (DirectSum.decompose 𝒲 (dCh x) n : V) := rfl

/-- Whenever `dCh x ∈ 𝒲 n`, `(dChWeight 𝒲 dCh n x : V) = dCh x`. -/
theorem coe_dChWeight_of_mem {dCh : V →ₗ[R] V} {n : ℕ} {x : 𝒲 n} (hx : dCh x ∈ 𝒲 n) :
    (dChWeight 𝒲 dCh n x : V) = dCh x := DirectSum.decompose_of_mem_same 𝒲 hx

/-- Weight-`n` restriction `𝒲 n →ₗ[R] 𝒲 n` of `G₀ : V →ₗ[R] V` via `decomposeLinearEquiv 𝒲`. -/
def G₀Weight (G₀ : V →ₗ[R] V) (n : ℕ) : 𝒲 n →ₗ[R] 𝒲 n :=
  ((DFinsupp.lapply n).comp (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap).comp
    (G₀.comp (𝒲 n).subtype)

/-- Definitional unfolding of `Superalgebra.G₀Weight`. -/
theorem G₀Weight_def (G₀ : V →ₗ[R] V) (n : ℕ) :
    G₀Weight 𝒲 G₀ n =
      ((DFinsupp.lapply n).comp (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap).comp
        (G₀.comp (𝒲 n).subtype) := rfl

/-- Underlying value of `G₀Weight 𝒲 G₀ n x` in `V`. -/
@[simp, grind =] theorem coe_G₀Weight_apply (G₀ : V →ₗ[R] V) (n : ℕ) (x : 𝒲 n) :
    (G₀Weight 𝒲 G₀ n x : V) = (DirectSum.decompose 𝒲 (G₀ x) n : V) := rfl

/-- Whenever `G₀ x ∈ 𝒲 n`, `(G₀Weight 𝒲 G₀ n x : V) = G₀ x`. -/
theorem coe_G₀Weight_of_mem {G₀ : V →ₗ[R] V} {n : ℕ} {x : 𝒲 n} (hx : G₀ x ∈ 𝒲 n) :
    (G₀Weight 𝒲 G₀ n x : V) = G₀ x := DirectSum.decompose_of_mem_same 𝒲 hx

end WeightRestrictions

section ConformalHomotopyProperties
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]

/-- For a conformal homotopy pair `(dCh, G₀)`, `(dChWeight 𝒲 dCh n x : V) = dCh x`. -/
theorem coe_dChWeight_of_isConformalHomotopyPair (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) (x : 𝒲 n) :
    (dChWeight 𝒲 dCh n x : V) = dCh x :=
  coe_dChWeight_of_mem 𝒲 (IsConformalHomotopyPair.dCh_mem (G₀ := G₀) n x.2)

/-- For a conformal homotopy pair `(dCh, G₀)`, `(G₀Weight 𝒲 G₀ n x : V) = G₀ x`. -/
theorem coe_G₀Weight_of_isConformalHomotopyPair (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) (x : 𝒲 n) :
    (G₀Weight 𝒲 G₀ n x : V) = G₀ x :=
  coe_G₀Weight_of_mem 𝒲 (IsConformalHomotopyPair.G₀_mem (dCh := dCh) n x.2)

/-- The restricted differential `dChWeight 𝒲 dCh n` squares to zero on `𝒲 n`. -/
theorem dChWeight_comp_self (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) :
    dChWeight 𝒲 dCh n ∘ₗ dChWeight 𝒲 dCh n = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero,
      coe_dChWeight_of_isConformalHomotopyPair 𝒲 dCh G₀ n]
    exact LinearMap.congr_fun (IsConformalHomotopyPair.dCh_sq (𝒲 := 𝒲) (G₀ := G₀)) (x : V)

/-- On weight `n`, `dChWeight` and `G₀Weight` anticommute to scalar multiplication by `(n : R)`. -/
@[simp, grind =] theorem dChWeight_G₀Weight_add_apply (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) (x : 𝒲 n) :
    dChWeight 𝒲 dCh n (G₀Weight 𝒲 G₀ n x) + G₀Weight 𝒲 G₀ n (dChWeight 𝒲 dCh n x) =
      (n : R) • x :=
  Subtype.ext <| by
    simp only [Submodule.coe_add, SetLike.val_smul,
      coe_dChWeight_of_isConformalHomotopyPair 𝒲 dCh G₀ n,
      coe_G₀Weight_of_isConformalHomotopyPair 𝒲 dCh G₀ n]
    exact IsConformalHomotopyPair.anticomm_on_weight n x.2

/-- Inclusion `(𝒲 n).subtype` intertwines `dChWeight 𝒲 dCh n` with `dCh`. -/
theorem subtype_comp_dChWeight (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) :
    (𝒲 n).subtype ∘ₗ dChWeight 𝒲 dCh n = dCh ∘ₗ (𝒲 n).subtype :=
  LinearMap.ext (coe_dChWeight_of_isConformalHomotopyPair 𝒲 dCh G₀ n)

/-- Projection `weightZeroProj 𝒲` intertwines `dCh` with `dChWeight 𝒲 dCh 0`. -/
theorem weightZeroProj_comp_dCh (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] :
    weightZeroProj 𝒲 ∘ₗ dCh = dChWeight 𝒲 dCh 0 ∘ₗ weightZeroProj 𝒲 :=
  DirectSum.decompose_lhom_ext 𝒲 fun n ↦ LinearMap.ext fun x ↦ by
    cases n with
    | zero =>
      apply Subtype.ext
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        weightZeroProj_of_mem_zero 𝒲 (IsConformalHomotopyPair.dCh_mem (G₀ := G₀) 0 x.2),
        weightZeroProj_coe 𝒲 x, coe_dChWeight_of_isConformalHomotopyPair 𝒲 dCh G₀ 0]
    | succ m =>
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        weightZeroProj_of_mem_succ 𝒲 m (IsConformalHomotopyPair.dCh_mem (G₀ := G₀) (m + 1) x.2),
        weightZeroProj_of_mem_succ 𝒲 m x.2, map_zero]

/-- **Unit-Weight Exactness**: whenever `(n : R)` is a unit in `R`, the weight-`n` subcomplex
`(𝒲 n, dChWeight 𝒲 dCh n)` is exact (`ker = range`). -/
theorem exact_on_weight_of_isUnit (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀]
    {n : ℕ} (hn : IsUnit (n : R)) :
    LinearMap.ker (dChWeight 𝒲 dCh n) = LinearMap.range (dChWeight 𝒲 dCh n) := by
  refine le_antisymm (fun x hx ↦ ?_) (fun _ ⟨y, hy⟩ ↦ ?_)
  · rw [LinearMap.mem_ker] at hx
    obtain ⟨u, hu⟩ := hn
    have hanti := dChWeight_G₀Weight_add_apply 𝒲 dCh G₀ n x
    rw [hx, map_zero, add_zero, ← hu] at hanti
    exact ⟨(↑u⁻¹ : R) • G₀Weight 𝒲 G₀ n x,
      by rw [map_smul, hanti, smul_smul, Units.inv_mul, one_smul]⟩
  · subst hy
    exact LinearMap.congr_fun (dChWeight_comp_self 𝒲 dCh G₀ n) y

/-- Whenever `IsUnit (n : R)`, `endCohomology (dChWeight 𝒲 dCh n)` is a subsingleton. -/
theorem subsingleton_endCohomology_dChWeight_of_isUnit (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] {n : ℕ} (hn : IsUnit (n : R)) :
    Subsingleton (LinearMap.endCohomology (dChWeight 𝒲 dCh n)) :=
  LinearMap.subsingleton_endCohomology_of_ker_le_range (exact_on_weight_of_isUnit 𝒲 dCh G₀ hn).le

end ConformalHomotopyProperties

/-- Over a commutative ring `R`, `d_{ch,n} ∘ G_{0,n} + G_{0,n} ∘ d_{ch,n} = (n : R) • id` in
`Module.End R (𝒲 n)`. -/
theorem dChWeight_comp_G₀Weight_add {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲] (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) :
    dChWeight 𝒲 dCh n ∘ₗ G₀Weight 𝒲 G₀ n + G₀Weight 𝒲 G₀ n ∘ₗ dChWeight 𝒲 dCh n =
      (n : R) • LinearMap.id :=
  LinearMap.ext (dChWeight_G₀Weight_add_apply 𝒲 dCh G₀ n)

/-! ### Global MSV contracting homotopy and cohomology isomorphism over `[Algebra ℚ R]` -/

section MSVQuasiIso
variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
variable (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]

/-- The global Malikov–Schechtman–Vaintrob contracting homotopy `msvHomotopy 𝒲 G₀ : V →ₗ[R] V`,
acting as `0` on `𝒲 0` and as `algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • G₀ v` on `𝒲 (n + 1)`. -/
def msvHomotopy (G₀ : V →ₗ[R] V) : V →ₗ[R] V :=
  (DirectSum.toModule R ℕ V fun
    | 0 => 0
    | n + 1 => algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • (G₀.comp (𝒲 (n + 1)).subtype)).comp
    (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap

/-- Definitional unfolding of `Superalgebra.msvHomotopy`. -/
theorem msvHomotopy_def (G₀ : V →ₗ[R] V) :
    msvHomotopy 𝒲 G₀ =
      (DirectSum.toModule R ℕ V fun
        | 0 => 0
        | n + 1 => algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • (G₀.comp (𝒲 (n + 1)).subtype)).comp
        (DirectSum.decomposeLinearEquiv 𝒲).toLinearMap := rfl

/-- On any weight-`0` element `v ∈ 𝒲 0`, `msvHomotopy 𝒲 G₀ v = 0`. -/
theorem msvHomotopy_of_mem_zero (G₀ : V →ₗ[R] V) {v : V} (hv : v ∈ 𝒲 0) :
    msvHomotopy 𝒲 G₀ v = 0 := by
  have hdec : DirectSum.decomposeLinearEquiv 𝒲 v = DirectSum.lof R ℕ (fun i ↦ 𝒲 i) 0 ⟨v, hv⟩ :=
    DirectSum.decompose_of_mem 𝒲 hv
  simp [msvHomotopy, hdec]

/-- On any `v ∈ 𝒲 (n + 1)`, `msvHomotopy 𝒲 G₀ v = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • G₀ v`. -/
theorem msvHomotopy_of_mem_succ (G₀ : V →ₗ[R] V) (n : ℕ) {v : V} (hv : v ∈ 𝒲 (n + 1)) :
    msvHomotopy 𝒲 G₀ v = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • G₀ v := by
  have hdec :
      DirectSum.decomposeLinearEquiv 𝒲 v = DirectSum.lof R ℕ (fun i ↦ 𝒲 i) (n + 1) ⟨v, hv⟩ :=
    DirectSum.decompose_of_mem 𝒲 hv
  simp [msvHomotopy, hdec]

/-- `msvHomotopy 𝒲 G₀` vanishes on every element of the weight-`0` submodule `𝒲 0`. -/
@[simp, grind =] theorem msvHomotopy_coe_zero (G₀ : V →ₗ[R] V) (x : 𝒲 0) :
    msvHomotopy 𝒲 G₀ (x : V) = 0 := msvHomotopy_of_mem_zero 𝒲 G₀ x.2

/-- On a weight-`(n + 1)` element `x : 𝒲 (n + 1)`, `msvHomotopy 𝒲 G₀` acts as `(n + 1)⁻¹ • G₀`. -/
@[simp, grind =] theorem msvHomotopy_coe_succ (G₀ : V →ₗ[R] V) (n : ℕ) (x : 𝒲 (n + 1)) :
    msvHomotopy 𝒲 G₀ (x : V) = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • G₀ (x : V) :=
  msvHomotopy_of_mem_succ 𝒲 G₀ n x.2

/-- `msvHomotopy 𝒲 G₀` preserves every conformal-weight submodule `𝒲 n`. -/
theorem msvHomotopy_mem (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀]
    (n : ℕ) {v : V} (hv : v ∈ 𝒲 n) : msvHomotopy 𝒲 G₀ v ∈ 𝒲 n := by
  cases n with
  | zero => rw [msvHomotopy_of_mem_zero 𝒲 G₀ hv]; exact (𝒲 0).zero_mem
  | succ m =>
    rw [msvHomotopy_of_mem_succ 𝒲 G₀ m hv]
    exact (𝒲 (m + 1)).smul_mem _ (IsConformalHomotopyPair.G₀_mem (dCh := dCh) (m + 1) hv)

/-- Over any commutative `ℚ`-algebra `R`, every positive-weight piece `𝒲 (n + 1)` is exact. -/
theorem exact_on_succ_weight (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) :
    LinearMap.ker (dChWeight 𝒲 dCh (n + 1)) = LinearMap.range (dChWeight 𝒲 dCh (n + 1)) := by
  refine exact_on_weight_of_isUnit 𝒲 dCh G₀ ?_
  have hq : IsUnit ((n + 1 : ℕ) : ℚ) :=
    Nat.cast_add_one (R := ℚ) n ▸ isUnit_iff_ne_zero.mpr (Nat.cast_add_one_ne_zero n)
  simpa using hq.map (algebraMap ℚ R)

/-- Over any commutative `ℚ`-algebra `R`, every positive-weight cohomology module
`endCohomology (dChWeight 𝒲 dCh (n + 1))` is a subsingleton. -/
theorem subsingleton_endCohomology_dChWeight_succ (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (n : ℕ) :
    Subsingleton (LinearMap.endCohomology (dChWeight 𝒲 dCh (n + 1))) :=
  LinearMap.subsingleton_endCohomology_of_ker_le_range (exact_on_succ_weight 𝒲 dCh G₀ n).le

/-- **Global MSV Contracting Homotopy Formula**:
`dCh ∘ₗ msvHomotopy 𝒲 G₀ + msvHomotopy 𝒲 G₀ ∘ₗ dCh = id - (𝒲 0).subtype ∘ₗ weightZeroProj 𝒲`. -/
theorem dCh_comp_msvHomotopy_add (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] :
    dCh ∘ₗ msvHomotopy 𝒲 G₀ + msvHomotopy 𝒲 G₀ ∘ₗ dCh =
      LinearMap.id - (𝒲 0).subtype ∘ₗ weightZeroProj 𝒲 :=
  DirectSum.decompose_lhom_ext 𝒲 fun n ↦ LinearMap.ext fun x ↦ by
    cases n with
    | zero =>
      simp [msvHomotopy_of_mem_zero 𝒲 G₀ (IsConformalHomotopyPair.dCh_mem (G₀ := G₀) 0 x.2)]
    | succ m =>
      have hdx : dCh x ∈ 𝒲 (m + 1) := IsConformalHomotopyPair.dCh_mem (G₀ := G₀) (m + 1) x.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, LinearMap.id_apply, msvHomotopy_coe_succ 𝒲 G₀ m x,
        msvHomotopy_of_mem_succ 𝒲 G₀ m hdx, weightZeroProj_of_mem_succ 𝒲 m x.2,
        Submodule.coe_zero, sub_zero, map_smul, ← smul_add,
        IsConformalHomotopyPair.anticomm_on_weight (m + 1) x.2, smul_smul]
      have hinv : algebraMap ℚ R ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R) (m + 1), Nat.cast_add_one, ← map_mul,
          inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m), map_one]
      rw [hinv, one_smul]

/-- **MSV Weight-Zero Cohomology Isomorphism**: over any commutative `ℚ`-algebra `R`, inclusion of
`(𝒲 0, dChWeight 𝒲 dCh 0) ↪ (V, dCh)` induces an explicit `R`-linear isomorphism on cohomology,
with inverse induced by `weightZeroProj 𝒲`. -/
def msvCohomologyLinearEquiv (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] :
    LinearMap.endCohomology (dChWeight 𝒲 dCh 0) ≃ₗ[R] LinearMap.endCohomology dCh :=
  LinearMap.endCohomologyEquivOfRetract (𝒲 0).subtype (weightZeroProj 𝒲) (msvHomotopy 𝒲 G₀)
    (subtype_comp_dChWeight 𝒲 dCh G₀ 0) (weightZeroProj_comp_dCh 𝒲 dCh G₀)
    (weightZeroProj_comp_subtype 𝒲) (dCh_comp_msvHomotopy_add 𝒲 dCh G₀)

/-- Definitional unfolding of `Superalgebra.msvCohomologyLinearEquiv`. -/
theorem msvCohomologyLinearEquiv_def (dCh G₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 dCh G₀] :
    msvCohomologyLinearEquiv 𝒲 dCh G₀ =
      LinearMap.endCohomologyEquivOfRetract (𝒲 0).subtype (weightZeroProj 𝒲) (msvHomotopy 𝒲 G₀)
        (subtype_comp_dChWeight 𝒲 dCh G₀ 0) (weightZeroProj_comp_dCh 𝒲 dCh G₀)
        (weightZeroProj_comp_subtype 𝒲) (dCh_comp_msvHomotopy_add 𝒲 dCh G₀) := rfl

/-- The forward linear map of `msvCohomologyLinearEquiv` is induced by `(𝒲 0).subtype`. -/
theorem toLinearMap_msvCohomologyLinearEquiv (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] :
    (msvCohomologyLinearEquiv 𝒲 dCh G₀).toLinearMap =
      LinearMap.endCohomologyMap (𝒲 0).subtype (subtype_comp_dChWeight 𝒲 dCh G₀ 0) := rfl

/-- The inverse linear map of `msvCohomologyLinearEquiv` is induced by `weightZeroProj 𝒲`. -/
theorem toLinearMap_msvCohomologyLinearEquiv_symm (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] :
    (msvCohomologyLinearEquiv 𝒲 dCh G₀).symm.toLinearMap =
      LinearMap.endCohomologyMap (weightZeroProj 𝒲) (weightZeroProj_comp_dCh 𝒲 dCh G₀) := rfl

/-- Forward action of `Superalgebra.msvCohomologyLinearEquiv` on a weight-`0` cocycle class. -/
@[simp, grind =] theorem msvCohomologyLinearEquiv_mk (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (z : LinearMap.ker (dChWeight 𝒲 dCh 0)) :
    msvCohomologyLinearEquiv 𝒲 dCh G₀ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(z.1 : V), LinearMap.map_mem_ker_of_comp_eq (𝒲 0).subtype
          (subtype_comp_dChWeight 𝒲 dCh G₀ 0) z.2⟩ := rfl

/-- Inverse action of `Superalgebra.msvCohomologyLinearEquiv` on a global cocycle class. -/
@[simp, grind =] theorem msvCohomologyLinearEquiv_symm_mk (dCh G₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 dCh G₀] (w : LinearMap.ker dCh) :
    (msvCohomologyLinearEquiv 𝒲 dCh G₀).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨weightZeroProj 𝒲 (w : V), LinearMap.map_mem_ker_of_comp_eq (weightZeroProj 𝒲)
          (weightZeroProj_comp_dCh 𝒲 dCh G₀) w.2⟩ := rfl

end MSVQuasiIso

end Superalgebra
