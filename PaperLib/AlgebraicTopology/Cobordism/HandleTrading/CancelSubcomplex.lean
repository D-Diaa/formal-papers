module

public import PaperLib.AlgebraicTopology.Cobordism.MorseComplex

import PaperLib.AlgebraicTopology.Cobordism.HandleTrading.Birth
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cancellation Subcomplex and Strong Deformation Retraction

Building on `PaperLib.AlgebraicTopology.Cobordism.MorseComplex`, this module constructs the
cancellation subcomplex `ChainComplex.cancelSubcomplex` associated with a $K$-linear functional
$\varphi \colon C_k \to K$ over a division ring $K$, replacing $C_k$ by $\ker(\varphi)$ and
$C_{k+1}$ by $\ker(\varphi \circ \partial_{k+1})$. Whenever a chain $v \in C_{k+1}$ satisfies
$\varphi(\partial_{k+1}(v)) = 1$, the inclusion admits an explicit strong deformation retraction
(`ChainComplex.cancelSubcomplexRetr`, `ChainComplex.cancelSubcomplexHomotopy`,
`ChainComplex.cancelSubcomplexHomotopyEquiv`), inducing homology isomorphisms in all degrees and
decrementing $c_k$, $c_{k+1}$, and $q_k$ by $1$.

## Main declarations

- `LinearMap.exists_apply_eq_one`: existence of a $K$-linear functional $\varphi \colon M \to K$
  with $\varphi(w) = 1$ for any nonzero vector $w \in M$ over a division ring $K$.
- `ChainComplex.cancelSubmodule`, `ChainComplex.cancelSubcomplexDiff`,
  `ChainComplex.cancelSubcomplex`, `ChainComplex.cancelSubcomplexIncl`: cancellation subcomplex
  associated with $\varphi \colon C_k \to K$ and its canonical chain inclusion.
- `ChainComplex.cancelRetrLinear`, `ChainComplex.cancelSubcomplexRetr`,
  `ChainComplex.cancelHomotopyHom`, `ChainComplex.cancelSubcomplexHomotopy`,
  `ChainComplex.cancelSubcomplexHomotopyEquiv`, `ChainComplex.cancelSubcomplexHomologyIso`:
  strong deformation retraction and homology isomorphisms
  $H_i(\mathrm{cancelSubcomplex}(C, k, \varphi)) \cong H_i(C)$ when
  $\varphi(\partial_{k+1}(v)) = 1$.
- `ChainComplex.bettiNumber_cancelSubcomplex`, `ChainComplex.chainRank_cancelSubcomplex_self`,
  `ChainComplex.chainRank_cancelSubcomplex_succ`, `ChainComplex.chainRank_cancelSubcomplex_of_ne`,
  `ChainComplex.boundaryRank_cancelSubcomplex_self`,
  `ChainComplex.boundaryRank_cancelSubcomplex_of_ne`: Betti invariance and exact chain-rank and
  boundary-rank transitions of `cancelSubcomplex`.
-/

@[expose] public section

section ElementaryPairCancellation
open CategoryTheory
universe v u

/-- Over a division ring $K$, every nonzero vector $w \in M$ admits a $K$-linear functional
$\varphi \colon M \to K$ with $\varphi(w) = 1$. -/
theorem LinearMap.exists_apply_eq_one {K : Type u} [DivisionRing K] {M : Type v}
    [AddCommGroup M] [Module K M] {w : M} (hw : w ≠ 0) :
    ∃ φ : M →ₗ[K] K, φ w = 1 := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Submodule.span K ({w} : Set M))
  refine ⟨(LinearEquiv.toSpanNonzeroSingleton K M w hw).symm.toLinearMap.comp
    ((Submodule.span K ({w} : Set M)).projectionOnto q hq), ?_⟩
  have hproj : ((Submodule.span K ({w} : Set M)).projectionOnto q hq) w =
      ⟨w, Submodule.mem_span_singleton_self w⟩ :=
    Submodule.projectionOnto_apply_left hq ⟨w, Submodule.mem_span_singleton_self w⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj]
  exact (LinearEquiv.toSpanNonzeroSingleton K M w hw).symm_apply_eq.mpr (by simp)

namespace ChainComplex

section CancelSubcomplex
variable {K : Type u} [DivisionRing K]

/-- Degree-$i$ submodule of the cancellation subcomplex: $\ker(\varphi) \le C_k$ at $i = k$,
$\ker(\varphi \circ \partial_{k+1}) \le C_{k+1}$ at $i = k + 1$, and $\top$ in all other
degrees. -/
def cancelSubmodule (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K)
    (i : ℕ) : Submodule K (C.X i) :=
  if h0 : i = k then
    Submodule.comap (C.XIsoOfEq h0).hom.hom (LinearMap.ker φ)
  else if h1 : i = k + 1 then
    Submodule.comap (C.XIsoOfEq h1).hom.hom (LinearMap.ker (φ.comp (C.d (k + 1) k).hom))
  else ⊤

/-- Definitional unfolding of `cancelSubmodule`. -/
lemma cancelSubmodule_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K)
    (i : ℕ) :
    cancelSubmodule C k φ i =
      if h0 : i = k then
        Submodule.comap (C.XIsoOfEq h0).hom.hom (LinearMap.ker φ)
      else if h1 : i = k + 1 then
        Submodule.comap (C.XIsoOfEq h1).hom.hom (LinearMap.ker (φ.comp (C.d (k + 1) k).hom))
      else ⊤ := rfl

/-- At degree $k$, `cancelSubmodule C k φ k` equals $\ker(\varphi)$. -/
@[simp, grind =]
lemma cancelSubmodule_self (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K) :
    cancelSubmodule C k φ k = LinearMap.ker φ := by
  rw [cancelSubmodule_def, dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl]
  ext x
  rfl

/-- At degree $k + 1$, `cancelSubmodule C k φ (k + 1)` equals
$\ker(\varphi \circ \partial_{k+1})$. -/
@[simp, grind =]
lemma cancelSubmodule_succ (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K) :
    cancelSubmodule C k φ (k + 1) = LinearMap.ker (φ.comp (C.d (k + 1) k).hom) := by
  rw [cancelSubmodule_def, dite_eq_right (Nat.succ_ne_self k), dite_eq_left rfl,
    HomologicalComplex.XIsoOfEq_rfl]
  ext x
  rfl

/-- Outside degrees $k$ and $k + 1$, `cancelSubmodule C k φ i` is the full module $\top$. -/
@[simp, grind =]
lemma cancelSubmodule_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K)
    {i : ℕ} (hik : i ≠ k) (hik1 : i ≠ k + 1) :
    cancelSubmodule C k φ i = ⊤ := by
  rw [cancelSubmodule_def, dite_eq_right hik, dite_eq_right hik1]

/-- Membership in `cancelSubmodule` at degree $k$ is equivalent to $\varphi(y) = 0$. -/
@[grind =]
lemma mem_cancelSubmodule_self (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (y : C.X k) :
    y ∈ cancelSubmodule C k φ k ↔ φ y = 0 := by
  rw [cancelSubmodule_self, LinearMap.mem_ker]

/-- Membership in `cancelSubmodule` at degree $k + 1$ is equivalent to
$\varphi(\partial_{k+1}(x)) = 0$. -/
@[grind =]
lemma mem_cancelSubmodule_succ (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (x : C.X (k + 1)) :
    x ∈ cancelSubmodule C k φ (k + 1) ↔ φ ((C.d (k + 1) k).hom x) = 0 := by
  rw [cancelSubmodule_succ, LinearMap.mem_ker, LinearMap.comp_apply]

/-- The differential of $C$ maps `cancelSubmodule` in degree $n + 1$ into degree $n$. -/
lemma diff_mem_cancelSubmodule (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (n : ℕ) (x : cancelSubmodule C k φ (n + 1)) :
    (C.d (n + 1) n).hom x.1 ∈ cancelSubmodule C k φ n := by
  by_cases hn0 : n = k
  · subst hn0
    rw [mem_cancelSubmodule_self]
    exact (mem_cancelSubmodule_succ C n φ x.1).mp x.2
  · by_cases hn1 : n = k + 1
    · subst hn1
      rw [mem_cancelSubmodule_succ]
      have hc := DFunLike.congr_fun
        (congr_arg ModuleCat.Hom.hom (C.d_comp_d (k + 2) (k + 1) k)) x.1
      simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] at hc
      rw [hc, map_zero]
    · rw [cancelSubmodule_of_ne C k φ hn0 hn1]
      trivial

/-- Restricted differential on `cancelSubmodule`. -/
def cancelSubcomplexDiff (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K)
    (n : ℕ) :
    ModuleCat.of K ↥(cancelSubmodule C k φ (n + 1)) ⟶
      ModuleCat.of K ↥(cancelSubmodule C k φ n) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨(C.d (n + 1) n).hom x.1, diff_mem_cancelSubmodule C k φ n x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (C.d (n + 1) n).hom x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (C.d (n + 1) n).hom r x.1) }

/-- Definitional unfolding of `cancelSubcomplexDiff`. -/
lemma cancelSubcomplexDiff_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (n : ℕ) :
    cancelSubcomplexDiff C k φ n =
      ModuleCat.ofHom
        { toFun := fun x ↦ ⟨(C.d (n + 1) n).hom x.1, diff_mem_cancelSubmodule C k φ n x⟩
          map_add' := fun x y ↦ Subtype.ext (map_add (C.d (n + 1) n).hom x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul (C.d (n + 1) n).hom r x.1) } := rfl

/-- Coerced evaluation of `cancelSubcomplexDiff` agrees with the ambient differential of $C$. -/
@[simp, grind =]
lemma cancelSubcomplexDiff_coe_apply (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (n : ℕ) (x : cancelSubmodule C k φ (n + 1)) :
    ((cancelSubcomplexDiff C k φ n).hom x).1 = (C.d (n + 1) n).hom x.1 := rfl

/-- Square-zero law $\partial_n \circ \partial_{n+1} = 0$ on `cancelSubcomplexDiff`. -/
lemma cancelSubcomplex_sq (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (n : ℕ) :
    cancelSubcomplexDiff C k φ (n + 1) ≫ cancelSubcomplexDiff C k φ n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hc := DFunLike.congr_fun
    (congr_arg ModuleCat.Hom.hom (C.d_comp_d (n + 2) (n + 1) n)) x.1
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply] at hc ⊢
  rw [cancelSubcomplexDiff_coe_apply, cancelSubcomplexDiff_coe_apply, Submodule.coe_zero]
  exact hc

/-- Cancellation subcomplex associated with a $K$-linear functional $\varphi \colon C_k \to K$,
replacing $C_k$ by $\ker(\varphi)$ and $C_{k+1}$ by $\ker(\varphi \circ \partial_{k+1})$ while
leaving all other chain modules unchanged. -/
def cancelSubcomplex (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K) :
    ChainComplex (ModuleCat.{u} K) ℕ :=
  ChainComplex.of
    (fun i ↦ ModuleCat.of K ↥(cancelSubmodule C k φ i))
    (cancelSubcomplexDiff C k φ)
    (cancelSubcomplex_sq C k φ)

/-- Definitional unfolding of `cancelSubcomplex` via `ChainComplex.of`. -/
lemma cancelSubcomplex_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K) :
    cancelSubcomplex C k φ =
      ChainComplex.of
        (fun i ↦ ModuleCat.of K ↥(cancelSubmodule C k φ i))
        (cancelSubcomplexDiff C k φ)
        (cancelSubcomplex_sq C k φ) := rfl

/-- Degree-$i$ chain module of `cancelSubcomplex C k φ` as `cancelSubmodule C k φ i`. -/
@[grind =]
lemma cancelSubcomplex_X (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K)
    (i : ℕ) :
    (cancelSubcomplex C k φ).X i = ModuleCat.of K ↥(cancelSubmodule C k φ i) := rfl

/-- Differential of `cancelSubcomplex C k φ` from degree $n + 1$ to $n$ is
`cancelSubcomplexDiff`. -/
@[simp, grind =]
lemma cancelSubcomplex_d_succ (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (n : ℕ) :
    (cancelSubcomplex C k φ).d (n + 1) n = cancelSubcomplexDiff C k φ n := by
  dsimp [cancelSubcomplex]
  exact ChainComplex.of_d _ _ n

/-- `cancelSubcomplex` preserves degreewise finite-dimensionality over a division ring $K$. -/
instance instModuleFiniteCancelSubcomplex (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (i : ℕ) [Module.Finite K (C.X i)] :
    Module.Finite K ((cancelSubcomplex C k φ).X i) :=
  inferInstanceAs (Module.Finite K ↥(cancelSubmodule C k φ i))

/-- Submodule inclusion commutes with the differentials of `cancelSubcomplex` and $C$. -/
lemma cancelSubcomplexIncl_comm (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    ModuleCat.ofHom (cancelSubmodule C k φ i).subtype ≫ C.d i j =
      (cancelSubcomplex C k φ).d i j ≫ ModuleCat.ofHom (cancelSubmodule C k φ j).subtype := by
  simp only [ComplexShape.down_Rel] at hij
  subst hij
  rw [cancelSubcomplex_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Canonical chain inclusion from `cancelSubcomplex C k φ` into $C$. -/
def cancelSubcomplexIncl (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (φ : C.X k →ₗ[K] K) :
    cancelSubcomplex C k φ ⟶ C where
  f i := ModuleCat.ofHom (cancelSubmodule C k φ i).subtype
  comm' := cancelSubcomplexIncl_comm C k φ

/-- Definitional unfolding of `cancelSubcomplexIncl`. -/
lemma cancelSubcomplexIncl_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) :
    cancelSubcomplexIncl C k φ =
      { f := fun i ↦ ModuleCat.ofHom (cancelSubmodule C k φ i).subtype
        comm' := cancelSubcomplexIncl_comm C k φ } := rfl

/-- Degree-$i$ component of `cancelSubcomplexIncl` sends a subtype element to its underlying
value. -/
@[simp, grind =]
lemma cancelSubcomplexIncl_f_apply (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) (i : ℕ) (x : cancelSubmodule C k φ i) :
    ((cancelSubcomplexIncl C k φ).f i).hom x = x.1 := rfl

/-- Degree-$i$ retraction linear map $C_i \to \mathrm{cancelSubmodule}(C, k, \varphi, i)$ associated
with $v \in C_{k+1}$ and $\varphi(\partial_{k+1}(v)) = 1$. -/
def cancelRetrLinear (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i : ℕ) :
    C.X i →ₗ[K] ↥(cancelSubmodule C k φ i) :=
  if h0 : i = k then
    { toFun := fun y ↦
        ⟨y - φ ((C.XIsoOfEq h0).hom.hom y) • (C.XIsoOfEq h0).inv.hom ((C.d (k + 1) k).hom v), by
          subst h0
          rw [mem_cancelSubmodule_self]
          simp [HomologicalComplex.XIsoOfEq_rfl, hφ]⟩
      map_add' := fun y₁ y₂ ↦ by
        apply Subtype.ext
        change _ = (y₁ - _) + (y₂ - _)
        simp only [map_add, add_smul]
        abel
      map_smul' := fun r y ↦ by
        apply Subtype.ext
        change _ = r • (y - _)
        simp only [map_smul, smul_eq_mul, mul_smul, smul_sub] }
  else if h1 : i = k + 1 then
    { toFun := fun x ↦
        ⟨x - φ ((C.d (k + 1) k).hom ((C.XIsoOfEq h1).hom.hom x)) • (C.XIsoOfEq h1).inv.hom v, by
          subst h1
          rw [mem_cancelSubmodule_succ]
          simp [HomologicalComplex.XIsoOfEq_rfl, hφ]⟩
      map_add' := fun x₁ x₂ ↦ by
        apply Subtype.ext
        change _ = (x₁ - _) + (x₂ - _)
        simp only [map_add, add_smul]
        abel
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        change _ = r • (x - _)
        simp only [map_smul, smul_eq_mul, mul_smul, smul_sub] }
  else
    { toFun := fun z ↦ ⟨z, by rw [cancelSubmodule_of_ne C k φ h0 h1]; trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Coerced evaluation of `cancelRetrLinear` at degree $k$:
$y \mapsto y - \varphi(y) \cdot \partial_{k+1}(v)$. -/
@[simp, grind =]
lemma cancelRetrLinear_coe_self (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (y : C.X k) :
    (cancelRetrLinear C k v φ hφ k y).1 = y - φ y • (C.d (k + 1) k).hom v := by
  dsimp only [cancelRetrLinear]
  rw [dite_eq_left rfl]
  simp [HomologicalComplex.XIsoOfEq_rfl]

/-- Coerced evaluation of `cancelRetrLinear` at degree $k + 1$:
$x \mapsto x - \varphi(\partial_{k+1}(x)) \cdot v$. -/
@[simp, grind =]
lemma cancelRetrLinear_coe_succ (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1)
    (x : C.X (k + 1)) :
    (cancelRetrLinear C k v φ hφ (k + 1) x).1 = x - φ ((C.d (k + 1) k).hom x) • v := by
  dsimp only [cancelRetrLinear]
  rw [dite_eq_right (Nat.succ_ne_self k), dite_eq_left rfl]
  simp [HomologicalComplex.XIsoOfEq_rfl]

/-- Outside degrees $k$ and $k + 1$, `cancelRetrLinear` acts as the identity on underlying
elements. -/
@[simp, grind =]
lemma cancelRetrLinear_coe_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1)
    {i : ℕ} (hik : i ≠ k) (hik1 : i ≠ k + 1) (z : C.X i) :
    (cancelRetrLinear C k v φ hφ i z).1 = z := by
  dsimp only [cancelRetrLinear]
  rw [dite_eq_right hik, dite_eq_right hik1]
  rfl

/-- `cancelRetrLinear` commutes with the differentials of $C$ and `cancelSubcomplex`. -/
lemma cancelSubcomplexRetr_comm (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1)
    (j i : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    ModuleCat.ofHom (cancelRetrLinear C k v φ hφ j) ≫ (cancelSubcomplex C k φ).d j i =
      C.d j i ≫ ModuleCat.ofHom (cancelRetrLinear C k v φ hφ i) := by
  simp only [ComplexShape.down_Rel] at hij
  subst hij
  rw [cancelSubcomplex_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((cancelSubcomplexDiff C k φ i).hom (cancelRetrLinear C k v φ hφ (i + 1) x)).1 =
    (cancelRetrLinear C k v φ hφ i ((C.d (i + 1) i).hom x)).1
  rw [cancelSubcomplexDiff_coe_apply]
  by_cases hik : i = k
  · subst hik
    rw [cancelRetrLinear_coe_succ, cancelRetrLinear_coe_self, map_sub, map_smul]
  · by_cases hik1 : i = k + 1
    · subst hik1
      have hc := DFunLike.congr_fun
        (congr_arg ModuleCat.Hom.hom (C.d_comp_d (k + 1 + 1) (k + 1) k)) x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] at hc
      rw [cancelRetrLinear_coe_of_ne C k v φ hφ (by omega) (by omega),
        cancelRetrLinear_coe_succ, hc, map_zero, zero_smul, sub_zero]
    · by_cases hik' : i + 1 = k
      · have hc := DFunLike.congr_fun
          (congr_arg ModuleCat.Hom.hom (C.d_comp_d (k + 1) k i)) v
        simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
          LinearMap.zero_apply] at hc
        rw [cancelRetrLinear_coe_of_ne C k v φ hφ hik hik1]
        subst hik'
        rw [cancelRetrLinear_coe_self, map_sub, map_smul, hc, smul_zero, sub_zero]
      · rw [cancelRetrLinear_coe_of_ne C k v φ hφ hik' (by omega),
          cancelRetrLinear_coe_of_ne C k v φ hφ hik hik1]

/-- Chain retraction $C \to \mathrm{cancelSubcomplex}(C, k, \varphi)$ associated with
$v \in C_{k+1}$ and $\varphi(\partial_{k+1}(v)) = 1$. -/
def cancelSubcomplexRetr (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    C ⟶ cancelSubcomplex C k φ where
  f i := ModuleCat.ofHom (cancelRetrLinear C k v φ hφ i)
  comm' := cancelSubcomplexRetr_comm C k v φ hφ

/-- Definitional unfolding of `cancelSubcomplexRetr`. -/
lemma cancelSubcomplexRetr_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    cancelSubcomplexRetr C k v φ hφ =
      { f := fun i ↦ ModuleCat.ofHom (cancelRetrLinear C k v φ hφ i)
        comm' := cancelSubcomplexRetr_comm C k v φ hφ } := rfl

/-- Degree-$i$ component of `cancelSubcomplexRetr` evaluates via `cancelRetrLinear`. -/
@[simp, grind =]
lemma cancelSubcomplexRetr_f_apply (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1)
    (i : ℕ) (x : C.X i) :
    ((cancelSubcomplexRetr C k v φ hφ).f i).hom x = cancelRetrLinear C k v φ hφ i x := rfl

/-- Restricting the chain retraction `cancelSubcomplexRetr` to `cancelSubcomplex` yields the
identity chain map. -/
@[simp, grind =]
theorem cancelSubcomplexIncl_comp_retr (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    cancelSubcomplexIncl C k φ ≫ cancelSubcomplexRetr C k v φ hφ =
      𝟙 (cancelSubcomplex C k φ) := by
  ext i x
  let x' : ↥(cancelSubmodule C k φ i) := x
  apply Subtype.ext
  change (cancelRetrLinear C k v φ hφ i x'.1).1 = x'.1
  have hx := x'.2
  by_cases hik : i = k
  · subst hik
    rw [mem_cancelSubmodule_self] at hx
    rw [cancelRetrLinear_coe_self, hx, zero_smul, sub_zero]
  · by_cases hik1 : i = k + 1
    · subst hik1
      rw [mem_cancelSubmodule_succ] at hx
      rw [cancelRetrLinear_coe_succ, hx, zero_smul, sub_zero]
    · exact cancelRetrLinear_coe_of_ne C k v φ hφ hik hik1 x'.1

/-- Degree-$(i, j)$ homotopy component sending $y \in C_k$ to $\varphi(y) \cdot v \in C_{k+1}$ and
vanishing outside $(k, k + 1)$. -/
def cancelHomotopyHom (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (i j : ℕ) : C.X i ⟶ C.X j :=
  if h : i = k ∧ j = k + 1 then
    ModuleCat.ofHom
      { toFun := fun y ↦ φ ((C.XIsoOfEq h.1).hom.hom y) • (C.XIsoOfEq h.2.symm).hom.hom v
        map_add' := fun y₁ y₂ ↦ by simp [add_smul]
        map_smul' := fun r y ↦ by simp [mul_smul] }
  else 0

/-- Definitional unfolding of `cancelHomotopyHom`. -/
lemma cancelHomotopyHom_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (i j : ℕ) :
    cancelHomotopyHom C k v φ i j =
      if h : i = k ∧ j = k + 1 then
        ModuleCat.ofHom
          { toFun := fun y ↦ φ ((C.XIsoOfEq h.1).hom.hom y) • (C.XIsoOfEq h.2.symm).hom.hom v
            map_add' := fun _ _ ↦ by simp [add_smul]
            map_smul' := fun _ _ ↦ by simp [mul_smul] }
      else 0 := rfl

/-- Evaluation of `cancelHomotopyHom` at degree pair $(k, k + 1)$:
$y \mapsto \varphi(y) \cdot v$. -/
@[simp, grind =]
lemma cancelHomotopyHom_self (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (y : C.X k) :
    (cancelHomotopyHom C k v φ k (k + 1)).hom y = φ y • v := by
  rw [cancelHomotopyHom_def, dite_eq_left ⟨rfl, rfl⟩]
  simp [HomologicalComplex.XIsoOfEq_rfl]

/-- Outside degree pair $(k, k + 1)$, `cancelHomotopyHom` vanishes. -/
@[simp, grind =]
lemma cancelHomotopyHom_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) {i j : ℕ} (h : ¬ (i = k ∧ j = k + 1)) :
    cancelHomotopyHom C k v φ i j = 0 := by
  rw [cancelHomotopyHom_def]
  exact dite_eq_right h

private lemma dNext_cancelHomotopyHom_of_ne_succ (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) {i : ℕ} (hi : i ≠ k + 1) :
    dNext i (cancelHomotopyHom C k v φ) = 0 := by
  cases i with
  | zero => exact dNext_eq_zero _ 0 (by simp)
  | succ m =>
    rw [dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 1) m),
      cancelHomotopyHom_of_ne C k v φ (fun h ↦ hi (congrArg (· + 1) h.1)), Limits.comp_zero]

/-- Explicit chain homotopy between $\mathrm{id}_C$ and
$\mathrm{cancelSubcomplexIncl} \circ \mathrm{cancelSubcomplexRetr}$. -/
noncomputable def cancelSubcomplexHomotopy (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    Homotopy (𝟙 C) (cancelSubcomplexRetr C k v φ hφ ≫ cancelSubcomplexIncl C k φ) where
  hom := cancelHomotopyHom C k v φ
  zero i j hij := cancelHomotopyHom_of_ne C k v φ fun h ↦ hij (by simp [h.1, h.2])
  comm i := by
    by_cases hik : i = k
    · subst hik
      rw [dNext_cancelHomotopyHom_of_ne_succ C i v φ (Nat.ne_of_lt (Nat.lt_succ_self i)),
        zero_add, prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (i + 1) i)]
      ext y
      simp only [HomologicalComplex.id_f, HomologicalComplex.comp_f, ModuleCat.hom_id,
        ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.id_apply, LinearMap.add_apply,
        LinearMap.comp_apply, cancelHomotopyHom_self, map_smul, cancelSubcomplexRetr_f_apply,
        cancelSubcomplexIncl_f_apply, cancelRetrLinear_coe_self, add_sub_cancel]
    · by_cases hik1 : i = k + 1
      · subst hik1
        have hprev : prevD (k + 1) (cancelHomotopyHom C k v φ) = 0 := by
          rw [prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (k + 2) (k + 1)),
            cancelHomotopyHom_of_ne C k v φ (by omega), Limits.zero_comp]
        rw [hprev, add_zero, dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (k + 1) k)]
        ext x
        simp only [HomologicalComplex.id_f, HomologicalComplex.comp_f, ModuleCat.hom_id,
          ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.id_apply, LinearMap.add_apply,
          LinearMap.comp_apply, cancelHomotopyHom_self, cancelSubcomplexRetr_f_apply,
          cancelSubcomplexIncl_f_apply, cancelRetrLinear_coe_succ, add_sub_cancel]
      · have hprev : prevD i (cancelHomotopyHom C k v φ) = 0 := by
          rw [prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (i + 1) i),
            cancelHomotopyHom_of_ne C k v φ (fun h ↦ hik h.1), Limits.zero_comp]
        rw [dNext_cancelHomotopyHom_of_ne_succ C k v φ hik1, hprev]
        ext z
        simp only [HomologicalComplex.id_f, HomologicalComplex.comp_f, zero_add,
          ModuleCat.hom_id, ModuleCat.hom_comp, LinearMap.id_apply, LinearMap.comp_apply,
          cancelSubcomplexRetr_f_apply, cancelSubcomplexIncl_f_apply,
          cancelRetrLinear_coe_of_ne C k v φ hφ hik hik1]

/-- The $(i, j)$-component of `cancelSubcomplexHomotopy` is `cancelHomotopyHom`. -/
@[simp, grind =]
lemma cancelSubcomplexHomotopy_hom (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i j : ℕ) :
    (cancelSubcomplexHomotopy C k v φ hφ).hom i j = cancelHomotopyHom C k v φ i j := rfl

/-- Strong deformation retraction chain-homotopy equivalence
$\mathrm{cancelSubcomplex}(C, k, \varphi) \simeq C$ associated with $\varphi(\partial_{k+1}(v)) =
1$. -/
noncomputable def cancelSubcomplexHomotopyEquiv (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    HomotopyEquiv (cancelSubcomplex C k φ) C where
  hom := cancelSubcomplexIncl C k φ
  inv := cancelSubcomplexRetr C k v φ hφ
  homotopyHomInvId := Homotopy.ofEq (cancelSubcomplexIncl_comp_retr C k v φ hφ)
  homotopyInvHomId := (cancelSubcomplexHomotopy C k v φ hφ).symm

/-- Definitional unfolding of `cancelSubcomplexHomotopyEquiv`. -/
lemma cancelSubcomplexHomotopyEquiv_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    cancelSubcomplexHomotopyEquiv C k v φ hφ =
      { hom := cancelSubcomplexIncl C k φ
        inv := cancelSubcomplexRetr C k v φ hφ
        homotopyHomInvId := Homotopy.ofEq (cancelSubcomplexIncl_comp_retr C k v φ hφ)
        homotopyInvHomId := (cancelSubcomplexHomotopy C k v φ hφ).symm } := rfl

/-- Forward chain map of `cancelSubcomplexHomotopyEquiv` is `cancelSubcomplexIncl`. -/
@[simp, grind =]
lemma cancelSubcomplexHomotopyEquiv_hom (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    (cancelSubcomplexHomotopyEquiv C k v φ hφ).hom = cancelSubcomplexIncl C k φ := rfl

/-- Inverse chain map of `cancelSubcomplexHomotopyEquiv` is `cancelSubcomplexRetr`. -/
@[simp, grind =]
lemma cancelSubcomplexHomotopyEquiv_inv (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    (cancelSubcomplexHomotopyEquiv C k v φ hφ).inv = cancelSubcomplexRetr C k v φ hφ := rfl

/-- Canonical homology isomorphism $H_i(\mathrm{cancelSubcomplex}(C, k, \varphi)) \cong H_i(C)$
induced by $(v, \varphi)$ with $\varphi(\partial_{k+1}(v)) = 1$. -/
noncomputable def cancelSubcomplexHomologyIso (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i : ℕ) :
    (cancelSubcomplex C k φ).homology i ≅ C.homology i :=
  (cancelSubcomplexHomotopyEquiv C k v φ hφ).toHomologyIso i

/-- Definitional unfolding of `cancelSubcomplexHomologyIso`. -/
lemma cancelSubcomplexHomologyIso_def (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i : ℕ) :
    cancelSubcomplexHomologyIso C k v φ hφ i =
      (cancelSubcomplexHomotopyEquiv C k v φ hφ).toHomologyIso i := rfl

/-- Forward homology map of `cancelSubcomplexHomologyIso` is induced by `cancelSubcomplexIncl`. -/
@[simp, grind =]
lemma cancelSubcomplexHomologyIso_hom (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i : ℕ) :
    (cancelSubcomplexHomologyIso C k v φ hφ i).hom =
      HomologicalComplex.homologyMap (cancelSubcomplexIncl C k φ) i := rfl

/-- Inverse homology map of `cancelSubcomplexHomologyIso` is induced by `cancelSubcomplexRetr`. -/
@[simp, grind =]
lemma cancelSubcomplexHomologyIso_inv (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (v : C.X (k + 1)) (φ : C.X k →ₗ[K] K) (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i : ℕ) :
    (cancelSubcomplexHomologyIso C k v φ hφ i).inv =
      HomologicalComplex.homologyMap (cancelSubcomplexRetr C k v φ hφ) i := rfl

/-- Given $\varphi(\partial_{k+1}(v)) = 1$, `cancelSubcomplex` preserves Betti numbers in all
degrees. -/
theorem bettiNumber_cancelSubcomplex {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ}
    {v : C.X (k + 1)} {φ : C.X k →ₗ[K] K} (hφ : φ ((C.d (k + 1) k).hom v) = 1) (i : ℕ) :
    bettiNumber K (cancelSubcomplex C k φ) i = bettiNumber K C i :=
  bettiNumber_eq_of_homotopyEquiv (cancelSubcomplexHomotopyEquiv C k v φ hφ) i

/-- Given $\varphi(\partial_{k+1}(v)) = 1$ and finite-dimensional $C_k$, `cancelSubcomplex`
decrements $c_k(C)$ by $1$: $c_k(\mathrm{cancelSubcomplex}(C, k, \varphi)) + 1 = c_k(C)$. -/
theorem chainRank_cancelSubcomplex_self {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X k)] {v : C.X (k + 1)} {φ : C.X k →ₗ[K] K}
    (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    chainRank K (cancelSubcomplex C k φ) k + 1 = chainRank K C k := by
  have hker := LinearMap.finrank_range_add_finrank_ker φ
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨c • (C.d (k + 1) k).hom v, by rw [map_smul, hφ, smul_eq_mul, mul_one]⟩
  have hrange : Module.finrank K (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hfin : chainRank K (cancelSubcomplex C k φ) k = Module.finrank K (LinearMap.ker φ) := by
    rw [chainRank_def, cancelSubcomplex_X]
    change Module.finrank K ↥(cancelSubmodule C k φ k) = _
    rw [cancelSubmodule_self]
  rw [hfin, chainRank_def]
  omega

/-- Given $\varphi(\partial_{k+1}(v)) = 1$ and finite-dimensional $C_{k+1}$, `cancelSubcomplex`
decrements $c_{k+1}(C)$ by $1$:
$c_{k+1}(\mathrm{cancelSubcomplex}(C, k, \varphi)) + 1 = c_{k+1}(C)$. -/
theorem chainRank_cancelSubcomplex_succ {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X (k + 1))] {v : C.X (k + 1)} {φ : C.X k →ₗ[K] K}
    (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    chainRank K (cancelSubcomplex C k φ) (k + 1) + 1 = chainRank K C (k + 1) := by
  let ψ : C.X (k + 1) →ₗ[K] K := φ.comp (C.d (k + 1) k).hom
  have hker := LinearMap.finrank_range_add_finrank_ker ψ
  have hsurj : Function.Surjective ψ := fun c ↦
    ⟨c • v, by rw [map_smul, LinearMap.comp_apply, hφ, smul_eq_mul, mul_one]⟩
  have hrange : Module.finrank K (LinearMap.range ψ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hfin : chainRank K (cancelSubcomplex C k φ) (k + 1) =
      Module.finrank K (LinearMap.ker ψ) := by
    rw [chainRank_def, cancelSubcomplex_X]
    change Module.finrank K ↥(cancelSubmodule C k φ (k + 1)) = _
    rw [cancelSubmodule_succ]
  rw [hfin, chainRank_def]
  omega

/-- Outside degrees $k$ and $k + 1$, `cancelSubcomplex` leaves $c_i(C)$ unchanged. -/
@[simp, grind =]
theorem chainRank_cancelSubcomplex_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (φ : C.X k →ₗ[K] K) {i : ℕ} (hik : i ≠ k) (hik1 : i ≠ k + 1) :
    chainRank K (cancelSubcomplex C k φ) i = chainRank K C i := by
  rw [chainRank_def, chainRank_def, cancelSubcomplex_X]
  change Module.finrank K ↥(cancelSubmodule C k φ i) = _
  rw [cancelSubmodule_of_ne C k φ hik hik1]
  exact Submodule.topEquiv.finrank_eq

/-- Given $\varphi(\partial_{k+1}(v)) = 1$ on a degreewise finite-dimensional complex $C$,
`cancelSubcomplex` decrements $q_k(C)$ by $1$:
$q_k(\mathrm{cancelSubcomplex}(C, k, \varphi)) + 1 = q_k(C)$. -/
theorem boundaryRank_cancelSubcomplex_self {C : ChainComplex (ModuleCat.{u} K) ℕ}
    [∀ j, Module.Finite K (C.X j)] {k : ℕ} {v : C.X (k + 1)} {φ : C.X k →ₗ[K] K}
    (hφ : φ ((C.d (k + 1) k).hom v) = 1) :
    boundaryRank K (cancelSubcomplex C k φ) k + 1 = boundaryRank K C k := by
  have hck := chainRank_cancelSubcomplex_self hφ
  have h := boundaryRank_shift_self_of_chainRank_shift (D := cancelSubcomplex C k φ) (C := C)
    (k := k) (δ := -1) (bettiNumber_cancelSubcomplex hφ) (by omega)
    (fun _ hx0 hx1 ↦ chainRank_cancelSubcomplex_of_ne C k φ hx0 hx1)
  omega

/-- Outside index $k$, `cancelSubcomplex` associated with $\varphi(\partial_{k+1}(v)) = 1$ leaves
every boundary rank $q_i(C)$ unchanged. -/
theorem boundaryRank_cancelSubcomplex_of_ne {C : ChainComplex (ModuleCat.{u} K) ℕ}
    [∀ j, Module.Finite K (C.X j)] {k i : ℕ} {v : C.X (k + 1)} {φ : C.X k →ₗ[K] K}
    (hφ : φ ((C.d (k + 1) k).hom v) = 1) (hik : i ≠ k) :
    boundaryRank K (cancelSubcomplex C k φ) i = boundaryRank K C i := by
  have hck := chainRank_cancelSubcomplex_self hφ
  have hck1 := chainRank_cancelSubcomplex_succ hφ
  exact boundaryRank_eq_of_chainRank_shift_of_ne (D := cancelSubcomplex C k φ) (C := C) (k := k)
    (δ := -1) (bettiNumber_cancelSubcomplex hφ) (by omega) (by omega)
    (fun _ hx0 hx1 ↦ chainRank_cancelSubcomplex_of_ne C k φ hx0 hx1) hik

end CancelSubcomplex
end ChainComplex
end ElementaryPairCancellation
