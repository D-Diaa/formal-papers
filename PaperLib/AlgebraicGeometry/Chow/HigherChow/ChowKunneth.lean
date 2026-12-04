module

public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Basic
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.FinCases

/-!
# Chow–Künneth Propagation: Products, Proper Descent, Excision, Stratifications, and Quotients

Reusable $\mathbb{Q}$-linear propagation theorems for the Chow–Künneth generating property
(`HasCKgP`, `HasCKgPUpTo`), the Chow–Künneth property (`HasCKP`), and the higher Chow–Künneth
generating property (`HasHigherCKgP`):

1. **Product stability**: `HasCKgP.prod_tensor`, `HasCKgP.prod`, and `HasCKgPUpTo.prod`.
2. **Proper surjective descent**: `HasCKgP.of_proper_surj`, `HasCKgPUpTo.of_proper_surj`,
   `HasCKgPUpTo.of_proper_surj_add`.
3. **Excision descent (four-lemma)**: `HasCKgP.of_excision`, `HasCKgPUpTo.of_excision`.
4. **Stratified `HasCKP` propagation (five-lemma)**: `HasCKP.of_stratified_step_of_bdry_act`,
   `HasCKP.of_stratified_step`, and `HasCKP.of_filtration`.
5. **Finite-group invariant and quotient descent**: `HasCKP.fixedPoints`, `HasCKP.quotient`,
   `HasHigherCKgP.fixedPoints`, `HasHigherCKgP.quotient`.
6. **Pullback kernel non-increasing lemma**: `pullback_kernel_nonincreasing`,
   `ker_le_ker_of_pullback_kernel_nonincreasing`,
   `injective_of_pullback_kernel_nonincreasing`.

## Main definitions

- `PaperLib.AlgebraicGeometry.HigherChow.baseActionFixedPoints`: restriction of a $G$-equivariant
  base action to $G$-invariant submodules.
- `PaperLib.AlgebraicGeometry.HigherChow.higherKunnethLHSAvgMap`: averaging projection on
  `higherKunnethLHS` onto $G$-invariants.

## Main results

- `PaperLib.AlgebraicGeometry.HigherChow.HasCKgP.prod_tensor`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKgP.prod`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKgPUpTo.prod`: product stability of `CKgP`.
- `PaperLib.AlgebraicGeometry.HigherChow.HasCKgP.of_proper_surj`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKgPUpTo.of_proper_surj`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKgPUpTo.of_proper_surj_add`: proper surjective
  descent of `CKgP`.
- `PaperLib.AlgebraicGeometry.HigherChow.HasCKgP.of_excision`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKgPUpTo.of_excision`: excision four-lemma descent.
- `PaperLib.AlgebraicGeometry.HigherChow.HasCKP.of_stratified_step`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKP.of_filtration`: modified five-lemma propagation
  of `CKP` across stratifications.
- `PaperLib.AlgebraicGeometry.HigherChow.HasCKP.fixedPoints`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKP.quotient`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasHigherCKgP.fixedPoints`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasHigherCKgP.quotient`: finite-group invariant and
  quotient descent.
- `PaperLib.AlgebraicGeometry.HigherChow.pullback_kernel_nonincreasing`,
  `PaperLib.AlgebraicGeometry.HigherChow.ker_le_ker_of_pullback_kernel_nonincreasing`,
  `PaperLib.AlgebraicGeometry.HigherChow.injective_of_pullback_kernel_nonincreasing`: pullback
  kernel non-increasing lemma.

## References

- J. P. Murre, "On a conjectural filtration on the Chow groups of an algebraic variety",
  *Indag. Math.* 4 (1993), 177–188, `doi:10.1016/0019-3577(93)90038-z`.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer, New York, 1998,
  `doi:10.1007/978-1-4612-1700-8`.
- C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511615177`.
- J. N. N. Iyer, "Murre's conjectures and explicit Chow–Künneth projectors for varieties with a
  nef tangent bundle", *Trans. Amer. Math. Soc.* 361 (2008), 1667–1681,
  `doi:10.1090/s0002-9947-08-04582-0`.
- J. Iyer, "Absolute Chow-Künneth decomposition for rational homogeneous bundles and for log
  homogeneous varieties", *Michigan Math. J.* 60 (2011), 79–91,
  `doi:10.1307/mmj/1301586305`.
- C. Vial, "Chow–Künneth decomposition for 3- and 4-folds fibred by varieties with trivial Chow
  group of zero-cycles", *J. Algebraic Geom.* 24 (2014), 51–80,
  `doi:10.1090/s1056-3911-2014-00616-0`.
- L. Fu, R. Laterveer, and C. Vial, "Multiplicative Chow–Künneth decompositions and varieties of
  cohomological K3 type", *Ann. Mat. Pura Appl.* 200 (2021), 2085–2126,
  `doi:10.1007/s10231-021-01070-0`.
-/

public section

namespace PaperLib.AlgebraicGeometry.HigherChow

open scoped TensorProduct DirectSum

/-! ### 1. Product stability of `HasCKgP` and `HasCKgPUpTo` -/

section ProductStability

/-- The tensor product of two surjective $\mathbb{Q}$-linear maps is surjective. -/
theorem tensorProduct_map_surjective {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module ℚ A₁] [AddCommGroup B₁] [Module ℚ B₁]
    [AddCommGroup A₂] [Module ℚ A₂] [AddCommGroup B₂] [Module ℚ B₂]
    {f : A₁ →ₗ[ℚ] B₁} {g : A₂ →ₗ[ℚ] B₂}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (TensorProduct.map f g) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b₁ b₂ =>
    obtain ⟨a₁, rfl⟩ := hf b₁
    obtain ⟨a₂, rfl⟩ := hg b₂
    exact ⟨a₁ ⊗ₜ[ℚ] a₂, rfl⟩
  | add x y hx hy =>
    obtain ⟨ax, rfl⟩ := hx
    obtain ⟨ay, rfl⟩ := hy
    exact ⟨ax + ay, map_add _ _ _⟩

/-- **Single-degree product stability of `CKgP`**: if $\kappa_X$ and $\kappa_Y$ are surjective
and $\mu : B_X \otimes_{\mathbb{Q}} B_Y \to B_{XY}$ is surjective, then
$\mu \circ (\kappa_X \otimes \kappa_Y)$ satisfies `HasCKgP`. -/
theorem HasCKgP.prod_tensor {AX BX AY BY BXY : Type*}
    [AddCommGroup AX] [Module ℚ AX] [AddCommGroup BX] [Module ℚ BX]
    [AddCommGroup AY] [Module ℚ AY] [AddCommGroup BY] [Module ℚ BY]
    [AddCommGroup BXY] [Module ℚ BXY]
    {κX : AX →ₗ[ℚ] BX} {κY : AY →ₗ[ℚ] BY} (μ : (BX ⊗[ℚ] BY) →ₗ[ℚ] BXY)
    (hX : HasCKgP κX) (hY : HasCKgP κY) (hμ : Function.Surjective μ) :
    HasCKgP (μ.comp (TensorProduct.map κX κY)) :=
  hμ.comp (tensorProduct_map_surjective hX hY)

/-- **Codimension-bounded product stability (`HasCKgPUpTo.prod`)**: if $\kappa_X$ and $\kappa_Y$
satisfy `HasCKgPUpTo` up to codimension $d$ and the product map $\mu_m :
\bigoplus_{i=0}^m (B_{X,i} \otimes_{\mathbb{Q}} B_{Y,m-i}) \to B_{XY,m}$ is surjective for
all $m \le d$, then the composite exterior product map on $X \times Y$ satisfies `HasCKgPUpTo`
up to codimension $d$. -/
theorem HasCKgPUpTo.prod {AX BX AY BY BXY : ℕ → Type*}
    [∀ k, AddCommGroup (AX k)] [∀ k, Module ℚ (AX k)]
    [∀ k, AddCommGroup (BX k)] [∀ k, Module ℚ (BX k)]
    [∀ k, AddCommGroup (AY k)] [∀ k, Module ℚ (AY k)]
    [∀ k, AddCommGroup (BY k)] [∀ k, Module ℚ (BY k)]
    [∀ k, AddCommGroup (BXY k)] [∀ k, Module ℚ (BXY k)]
    (κX : ∀ k, AX k →ₗ[ℚ] BX k) (κY : ∀ k, AY k →ₗ[ℚ] BY k)
    (μ : ∀ m, (⨁ i : Fin (m + 1), BX i.1 ⊗[ℚ] BY (m - i.1)) →ₗ[ℚ] BXY m)
    {d : ℕ} (hX : HasCKgPUpTo (fun k x ↦ κX k x) d)
    (hY : HasCKgPUpTo (fun k x ↦ κY k x) d)
    (hμ : ∀ m ≤ d, Function.Surjective (μ m)) :
    HasCKgPUpTo
      (fun m x ↦ (μ m)
        (DirectSum.lmap
          (fun i : Fin (m + 1) ↦ TensorProduct.map (κX i.1) (κY (m - i.1))) x))
      d := by
  intro m hm
  refine (hμ m hm).comp ?_
  have hterm : ∀ i : Fin (m + 1),
      Function.Surjective (TensorProduct.map (κX i.1) (κY (m - i.1))) := fun i ↦
    tensorProduct_map_surjective
      (hX i.1 ((Nat.le_of_lt_succ i.2).trans hm))
      (hY (m - i.1) ((Nat.sub_le m i.1).trans hm))
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i x =>
    obtain ⟨a, ha⟩ := hterm i x
    exact ⟨DirectSum.of _ i a, by simp [DirectSum.lmap_of, ha]⟩
  | add x y hx hy =>
    obtain ⟨ax, rfl⟩ := hx
    obtain ⟨ay, rfl⟩ := hy
    exact ⟨ax + ay, map_add _ _ _⟩

/-- **Unbounded graded product stability (`HasCKgP.prod`)**: if $\kappa_{X,k}$ and $\kappa_{Y,l}$
are surjective for all $k, l \in \mathbb{N}$ and $\mu_m$ is surjective for all $m \in \mathbb{N}$,
then the product exterior map is surjective in every codimension $m$. -/
theorem HasCKgP.prod {AX BX AY BY BXY : ℕ → Type*}
    [∀ k, AddCommGroup (AX k)] [∀ k, Module ℚ (AX k)]
    [∀ k, AddCommGroup (BX k)] [∀ k, Module ℚ (BX k)]
    [∀ k, AddCommGroup (AY k)] [∀ k, Module ℚ (AY k)]
    [∀ k, AddCommGroup (BY k)] [∀ k, Module ℚ (BY k)]
    [∀ k, AddCommGroup (BXY k)] [∀ k, Module ℚ (BXY k)]
    (κX : ∀ k, AX k →ₗ[ℚ] BX k) (κY : ∀ k, AY k →ₗ[ℚ] BY k)
    (μ : ∀ m, (⨁ i : Fin (m + 1), BX i.1 ⊗[ℚ] BY (m - i.1)) →ₗ[ℚ] BXY m)
    (hX : ∀ k, HasCKgP (κX k)) (hY : ∀ l, HasCKgP (κY l))
    (hμ : ∀ m, Function.Surjective (μ m)) (m : ℕ) :
    HasCKgP ((μ m).comp
      (DirectSum.lmap (fun i : Fin (m + 1) ↦ TensorProduct.map (κX i.1) (κY (m - i.1))))) :=
  HasCKgPUpTo.prod κX κY μ (d := m) (fun k _ ↦ hX k) (fun l _ ↦ hY l) (fun n _ ↦ hμ n) m
    le_rfl

end ProductStability

/-! ### 2. Proper surjective descent -/

section ProperSurjDescent

/-- **Proper surjective descent of `HasCKgP`**: if $\pi_* : B' \to B$ is surjective and
$\pi_* \circ \kappa' = \kappa \circ \varphi$, then `HasCKgP κ'` implies `HasCKgP κ`. -/
theorem HasCKgP.of_proper_surj {A' B' A B : Type*}
    [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B']
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {κ' : A' →ₗ[ℚ] B'} (κ : A →ₗ[ℚ] B) (φ : A' →ₗ[ℚ] A)
    (πPush : B' →ₗ[ℚ] B)
    (hκ' : HasCKgP κ') (hsurj : Function.Surjective πPush)
    (hcomm : πPush.comp κ' = κ.comp φ) : HasCKgP κ := by
  intro b
  obtain ⟨b', rfl⟩ := hsurj b
  obtain ⟨a', rfl⟩ := hκ' b'
  exact ⟨φ a', (LinearMap.congr_fun hcomm a').symm⟩

/-- **Codimension-shifted proper surjective descent (`HasCKgPUpTo.of_proper_surj`)**: for a
proper surjection of relative dimension $e \le d$, `HasCKgPUpTo κ' d` implies
`HasCKgPUpTo κ (d - e)`. -/
theorem HasCKgPUpTo.of_proper_surj {A' B' A B : ℕ → Type*}
    [∀ k, AddCommGroup (A' k)] [∀ k, Module ℚ (A' k)]
    [∀ k, AddCommGroup (B' k)] [∀ k, Module ℚ (B' k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℚ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℚ (B k)]
    {d e : ℕ}
    (κ' : ∀ m, A' m →ₗ[ℚ] B' m) (κ : ∀ k, A k →ₗ[ℚ] B k)
    (φ : ∀ k, A' (k + e) →ₗ[ℚ] A k) (πPush : ∀ k, B' (k + e) →ₗ[ℚ] B k)
    (hed : e ≤ d) (hκ' : HasCKgPUpTo (fun m x ↦ κ' m x) d)
    (hsurj : ∀ k ≤ d - e, Function.Surjective (πPush k))
    (hcomm : ∀ k ≤ d - e, (πPush k).comp (κ' (k + e)) = (κ k).comp (φ k)) :
    HasCKgPUpTo (fun k x ↦ κ k x) (d - e) := fun k hk ↦
  HasCKgP.of_proper_surj (κ k) (φ k) (πPush k)
    (hκ' (k + e) (Nat.add_le_of_le_sub hed hk)) (hsurj k hk) (hcomm k hk)

/-- Additive codimension-shift formulation of `HasCKgPUpTo.of_proper_surj`: `HasCKgPUpTo κ'
(d + e)` descends to `HasCKgPUpTo κ d` without side conditions on $e$ and $d$. -/
theorem HasCKgPUpTo.of_proper_surj_add {A' B' A B : ℕ → Type*}
    [∀ k, AddCommGroup (A' k)] [∀ k, Module ℚ (A' k)]
    [∀ k, AddCommGroup (B' k)] [∀ k, Module ℚ (B' k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℚ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℚ (B k)]
    {d e : ℕ}
    (κ' : ∀ m, A' m →ₗ[ℚ] B' m) (κ : ∀ k, A k →ₗ[ℚ] B k)
    (φ : ∀ k, A' (k + e) →ₗ[ℚ] A k) (πPush : ∀ k, B' (k + e) →ₗ[ℚ] B k)
    (hκ' : HasCKgPUpTo (fun m x ↦ κ' m x) (d + e))
    (hsurj : ∀ k ≤ d, Function.Surjective (πPush k))
    (hcomm : ∀ k ≤ d, (πPush k).comp (κ' (k + e)) = (κ k).comp (φ k)) :
    HasCKgPUpTo (fun k x ↦ κ k x) d := fun k hk ↦
  HasCKgP.of_proper_surj (κ k) (φ k) (πPush k)
    (hκ' (k + e) (Nat.add_le_add_right hk e)) (hsurj k hk) (hcomm k hk)

end ProperSurjDescent

/-! ### 3. Excision four-lemma descent for `HasCKgP` and `HasCKgPUpTo` -/

section ExcisionDescent

/-- **Four-lemma excision descent (`HasCKgP.of_excision`)**: across a commutative diagram
with `jA` surjective and `BZ --[iB]--> BX --[jB]--> BU` exact at `BX`, if `κZ` and `κU`
satisfy `HasCKgP`, then `κX` satisfies `HasCKgP`. -/
theorem HasCKgP.of_excision {AZ AX AU BZ BX BU : Type*}
    [AddCommGroup AZ] [Module ℚ AZ] [AddCommGroup AX] [Module ℚ AX]
    [AddCommGroup AU] [Module ℚ AU] [AddCommGroup BZ] [Module ℚ BZ]
    [AddCommGroup BX] [Module ℚ BX] [AddCommGroup BU] [Module ℚ BU]
    (iA : AZ →ₗ[ℚ] AX) (jA : AX →ₗ[ℚ] AU)
    (iB : BZ →ₗ[ℚ] BX) (jB : BX →ₗ[ℚ] BU)
    {κZ : AZ →ₗ[ℚ] BZ} (κX : AX →ₗ[ℚ] BX) {κU : AU →ₗ[ℚ] BU}
    (hjA : Function.Surjective jA) (hexB : Function.Exact iB jB)
    (hcomm1 : κX.comp iA = iB.comp κZ) (hcomm2 : jB.comp κX = κU.comp jA)
    (hκZ : HasCKgP κZ) (hκU : HasCKgP κU) : HasCKgP κX := by
  intro y
  obtain ⟨u, hu⟩ := hκU (jB y)
  obtain ⟨x, rfl⟩ := hjA u
  have hker : jB (y - κX x) = 0 := by
    rw [map_sub, ← hu, ← LinearMap.comp_apply jB κX x, hcomm2, LinearMap.comp_apply, sub_self]
  obtain ⟨z, hz⟩ := (hexB (y - κX x)).mp hker
  obtain ⟨a, rfl⟩ := hκZ z
  refine ⟨x + iA a, ?_⟩
  rw [map_add, ← LinearMap.comp_apply κX iA a, hcomm1, LinearMap.comp_apply, hz,
    add_sub_cancel]

/-- **Codimension-bounded excision descent (`HasCKgPUpTo.of_excision`)**: for a closed complement
$Z \hookrightarrow X \hookleftarrow U$ of pure codimension $e \le d$, `HasCKgPUpTo κU d` and
`HasCKgPUpTo κZ (d - e)` imply `HasCKgPUpTo κX d`. Below codimension $e$, $j_{B,k}$ is injective;
in codimensions $e \le k \le d$, exactness at $B_{X,k}$ invokes `HasCKgP.of_excision`. -/
theorem HasCKgPUpTo.of_excision {AZ AX AU BZ BX BU : ℕ → Type*}
    [∀ k, AddCommGroup (AZ k)] [∀ k, Module ℚ (AZ k)]
    [∀ k, AddCommGroup (AX k)] [∀ k, Module ℚ (AX k)]
    [∀ k, AddCommGroup (AU k)] [∀ k, Module ℚ (AU k)]
    [∀ k, AddCommGroup (BZ k)] [∀ k, Module ℚ (BZ k)]
    [∀ k, AddCommGroup (BX k)] [∀ k, Module ℚ (BX k)]
    [∀ k, AddCommGroup (BU k)] [∀ k, Module ℚ (BU k)]
    {d e : ℕ}
    (iA : ∀ k, AZ k →ₗ[ℚ] AX (k + e)) (jA : ∀ k, AX k →ₗ[ℚ] AU k)
    (iB : ∀ k, BZ k →ₗ[ℚ] BX (k + e)) (jB : ∀ k, BX k →ₗ[ℚ] BU k)
    (κZ : ∀ k, AZ k →ₗ[ℚ] BZ k) (κX : ∀ k, AX k →ₗ[ℚ] BX k)
    (κU : ∀ k, AU k →ₗ[ℚ] BU k)
    (hed : e ≤ d)
    (hjA : ∀ k ≤ d, Function.Surjective (jA k))
    (hlow : ∀ k < e, Function.Injective (jB k))
    (hexB : ∀ k ≤ d - e, Function.Exact (iB k) (jB (k + e)))
    (hcomm1 : ∀ k ≤ d - e, (κX (k + e)).comp (iA k) = (iB k).comp (κZ k))
    (hcomm2 : ∀ k ≤ d, (jB k).comp (κX k) = (κU k).comp (jA k))
    (hκZ : HasCKgPUpTo (fun k x ↦ κZ k x) (d - e))
    (hκU : HasCKgPUpTo (fun k x ↦ κU k x) d) :
    HasCKgPUpTo (fun k x ↦ κX k x) d := by
  intro k hk
  by_cases hke : k < e
  · intro y
    obtain ⟨u, hu⟩ := hκU k hk (jB k y)
    obtain ⟨x, rfl⟩ := hjA k hk u
    refine ⟨x, hlow k hke ?_⟩
    rw [← LinearMap.comp_apply (jB k) (κX k) x, hcomm2 k hk, LinearMap.comp_apply]
    exact hu
  · have hle : e ≤ k := Nat.le_of_not_lt hke
    obtain ⟨m, hmk⟩ : ∃ m, m + e = k := ⟨k - e, Nat.sub_add_cancel hle⟩
    have hmd : m ≤ d - e := by omega
    subst hmk
    exact HasCKgP.of_excision (iA m) (jA (m + e)) (iB m) (jB (m + e)) (κX (m + e))
      (hjA (m + e) hk) (hexB m hmd) (hcomm1 m hmd) (hcomm2 (m + e) hk)
      (hκZ m hmd) (hκU (m + e) hk)

end ExcisionDescent

/-! ### 4. Stratified `HasCKP` propagation via five-lemma diagram chase -/

section StratifiedCKP

/-- **Modified five-lemma step for `HasCKP`**: given an exact localization sequence
$C_{U,1} \xrightarrow{\partial_U} C_{Z,0} \xrightarrow{i_*} C_{X,0} \xrightarrow{j^*}
C_{U,0} \to 0$ and the corresponding product localization sequence
$C_{UY,1} \xrightarrow{\partial_{XY}} C_{ZY,0} \xrightarrow{i_{XY,*}} C_{XY,0}
\xrightarrow{j_{XY}^*} C_{UY,0} \to 0$, if the connecting homomorphism $\partial_U$ vanishes
on the base scalar action $K_1 \cdot C_{U,0}$, then `HasCKP κZ0`, `HasCKP κU0`, and
`HasHigherCKgP κU1` imply `HasCKP κX0`. -/
theorem HasCKP.of_stratified_step_of_bdry_act
    {K1 C1_U C0_Z C0_X C0_U B0 B1 C1_UY C0_ZY C0_XY C0_UY : Type*}
    [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C1_U] [Module ℚ C1_U] [AddCommGroup C0_Z] [Module ℚ C0_Z]
    [AddCommGroup C0_X] [Module ℚ C0_X] [AddCommGroup C0_U] [Module ℚ C0_U]
    [AddCommGroup B0] [Module ℚ B0] [AddCommGroup B1] [Module ℚ B1]
    [AddCommGroup C1_UY] [Module ℚ C1_UY] [AddCommGroup C0_ZY] [Module ℚ C0_ZY]
    [AddCommGroup C0_XY] [Module ℚ C0_XY] [AddCommGroup C0_UY] [Module ℚ C0_UY]
    {actU : K1 →ₗ[ℚ] C0_U →ₗ[ℚ] C1_U} {actY : K1 →ₗ[ℚ] B0 →ₗ[ℚ] B1}
    (bdryU : C1_U →ₗ[ℚ] C0_Z) (iPush : C0_Z →ₗ[ℚ] C0_X) (jStar : C0_X →ₗ[ℚ] C0_U)
    (bdryXY : C1_UY →ₗ[ℚ] C0_ZY) (iPushXY : C0_ZY →ₗ[ℚ] C0_XY)
    (jStarXY : C0_XY →ₗ[ℚ] C0_UY)
    (κU1 : higherKunnethLHS actU actY →ₗ[ℚ] C1_UY)
    (κZ0 : (C0_Z ⊗[ℚ] B0) →ₗ[ℚ] C0_ZY)
    (κX0 : (C0_X ⊗[ℚ] B0) →ₗ[ℚ] C0_XY)
    (κU0 : (C0_U ⊗[ℚ] B0) →ₗ[ℚ] C0_UY)
    (hexU : IsExactLocalization bdryU iPush jStar)
    (hexXY : IsExactLocalization bdryXY iPushXY jStarXY)
    (hbdry_act : ∀ (α : K1) (γ : C0_U), bdryU (actU α γ) = 0)
    (hsq1_inl : ∀ (α : C1_U) (b : B0),
      bdryXY (κU1 (higherKunnethLHS.inl actU actY (α ⊗ₜ[ℚ] b))) =
        κZ0 ((bdryU α) ⊗ₜ[ℚ] b))
    (hsq1_inr : ∀ (u : C0_U) (b₁ : B1),
      bdryXY (κU1 (higherKunnethLHS.inr actU actY (u ⊗ₜ[ℚ] b₁))) = 0)
    (hsq2 : iPushXY.comp κZ0 = κX0.comp (iPush.rTensor B0))
    (hsq3 : jStarXY.comp κX0 = κU0.comp (jStar.rTensor B0))
    (hκU1 : HasHigherCKgP κU1) (hκZ0 : HasCKP κZ0) (hκU0 : HasCKP κU0) :
    HasCKP κX0 := by
  have hexTop := hexU.rTensor B0
  let top1 : higherKunnethLHS actU actY →ₗ[ℚ] (C0_Z ⊗[ℚ] B0) :=
    higherKunnethLHS.lift (bdryU.rTensor B0) 0 fun α βU βY ↦ by
      simp [hbdry_act α βU]
  have hsq1 : bdryXY.comp κU1 = κZ0.comp top1 := by
    apply higherKunnethLHS.hom_ext
    · apply TensorProduct.ext'
      intro α b
      simp only [LinearMap.comp_apply, top1, higherKunnethLHS.lift_inl, LinearMap.rTensor_tmul]
      exact hsq1_inl α b
    · apply TensorProduct.ext'
      intro u b₁
      simp only [LinearMap.comp_apply, top1, higherKunnethLHS.lift_inr, LinearMap.zero_apply,
        map_zero]
      exact hsq1_inr u b₁
  have hcomp0 : (iPush.rTensor B0).comp top1 = 0 := by
    apply higherKunnethLHS.hom_ext
    · apply TensorProduct.ext'
      intro α b
      have h0 : iPush (bdryU α) = 0 := (hexU.exact_bdry_push (bdryU α)).mpr ⟨α, rfl⟩
      simp only [LinearMap.comp_apply, top1, higherKunnethLHS.lift_inl, LinearMap.rTensor_tmul,
        h0, TensorProduct.zero_tmul, LinearMap.zero_apply]
    · apply TensorProduct.ext'
      intro u b₁
      simp only [LinearMap.comp_apply, top1, higherKunnethLHS.lift_inr, LinearMap.zero_apply,
        map_zero]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have hjU : κU0 ((jStar.rTensor B0) s) = 0 := by
      rw [← LinearMap.comp_apply κU0 (jStar.rTensor B0) s, ← hsq3, LinearMap.comp_apply, hs,
        map_zero]
    have hjs : (jStar.rTensor B0) s = 0 :=
      hκU0.injective (hjU.trans (map_zero κU0).symm)
    obtain ⟨w, hw⟩ := (hexTop.exact_push_pull s).mp hjs
    have hiXY : iPushXY (κZ0 w) = 0 := by
      rw [← LinearMap.comp_apply iPushXY κZ0 w, hsq2, LinearMap.comp_apply, hw, hs]
    obtain ⟨u, hu⟩ := (hexXY.exact_bdry_push (κZ0 w)).mp hiXY
    obtain ⟨h, rfl⟩ := hκU1 u
    have hw' : κZ0 w = κZ0 (top1 h) := by
      rw [← hu, ← LinearMap.comp_apply bdryXY κU1 h, hsq1, LinearMap.comp_apply]
    have hwt : w = top1 h := hκZ0.injective hw'
    rw [← hw, hwt, ← LinearMap.comp_apply (iPush.rTensor B0) top1 h, hcomp0,
      LinearMap.zero_apply]
  · intro x
    obtain ⟨t, ht⟩ := hκU0.surjective (jStarXY x)
    obtain ⟨s, rfl⟩ := hexTop.surjective t
    have hker : jStarXY (x - κX0 s) = 0 := by
      rw [map_sub, ← ht, ← LinearMap.comp_apply jStarXY κX0 s, hsq3, LinearMap.comp_apply,
        sub_self]
    obtain ⟨z, hz⟩ := (hexXY.exact_push_pull (x - κX0 s)).mp hker
    obtain ⟨w, rfl⟩ := hκZ0.surjective z
    refine ⟨s + (iPush.rTensor B0) w, ?_⟩
    rw [map_add, ← LinearMap.comp_apply κX0 (iPush.rTensor B0) w, ← hsq2,
      LinearMap.comp_apply, hz, add_sub_cancel]

/-- **Modified five-lemma step for `HasCKP`** deriving $\partial_U(\alpha \cdot \gamma) = 0$
directly from restriction compatibility on $C_1$ via `connectingHom_baseAction_eq_zero`. -/
theorem HasCKP.of_stratified_step
    {K1 C0_X C1_X C0_U C1_U C0_Z B0 B1 C1_UY C0_ZY C0_XY C0_UY : Type*}
    [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C0_X] [Module ℚ C0_X] [AddCommGroup C1_X] [Module ℚ C1_X]
    [AddCommGroup C0_U] [Module ℚ C0_U] [AddCommGroup C1_U] [Module ℚ C1_U]
    [AddCommGroup C0_Z] [Module ℚ C0_Z]
    [AddCommGroup B0] [Module ℚ B0] [AddCommGroup B1] [Module ℚ B1]
    [AddCommGroup C1_UY] [Module ℚ C1_UY] [AddCommGroup C0_ZY] [Module ℚ C0_ZY]
    [AddCommGroup C0_XY] [Module ℚ C0_XY] [AddCommGroup C0_UY] [Module ℚ C0_UY]
    (actX : K1 →ₗ[ℚ] C0_X →ₗ[ℚ] C1_X) {actU : K1 →ₗ[ℚ] C0_U →ₗ[ℚ] C1_U}
    {actY : K1 →ₗ[ℚ] B0 →ₗ[ℚ] B1}
    (bdryU : C1_U →ₗ[ℚ] C0_Z) (iPush : C0_Z →ₗ[ℚ] C0_X) (jStar : C0_X →ₗ[ℚ] C0_U)
    (j1Star : C1_X →ₗ[ℚ] C1_U)
    (bdryXY : C1_UY →ₗ[ℚ] C0_ZY) (iPushXY : C0_ZY →ₗ[ℚ] C0_XY)
    (jStarXY : C0_XY →ₗ[ℚ] C0_UY)
    (κU1 : higherKunnethLHS actU actY →ₗ[ℚ] C1_UY)
    (κZ0 : (C0_Z ⊗[ℚ] B0) →ₗ[ℚ] C0_ZY)
    (κX0 : (C0_X ⊗[ℚ] B0) →ₗ[ℚ] C0_XY)
    (κU0 : (C0_U ⊗[ℚ] B0) →ₗ[ℚ] C0_UY)
    (hexU : IsExactLocalization bdryU iPush jStar)
    (hexXY : IsExactLocalization bdryXY iPushXY jStarXY)
    (hex1 : Function.Exact j1Star bdryU)
    (hact_comm : ∀ (α : K1) (β : C0_X), actU α (jStar β) = j1Star (actX α β))
    (hsq1_inl : ∀ (α : C1_U) (b : B0),
      bdryXY (κU1 (higherKunnethLHS.inl actU actY (α ⊗ₜ[ℚ] b))) =
        κZ0 ((bdryU α) ⊗ₜ[ℚ] b))
    (hsq1_inr : ∀ (u : C0_U) (b₁ : B1),
      bdryXY (κU1 (higherKunnethLHS.inr actU actY (u ⊗ₜ[ℚ] b₁))) = 0)
    (hsq2 : iPushXY.comp κZ0 = κX0.comp (iPush.rTensor B0))
    (hsq3 : jStarXY.comp κX0 = κU0.comp (jStar.rTensor B0))
    (hκU1 : HasHigherCKgP κU1) (hκZ0 : HasCKP κZ0) (hκU0 : HasCKP κU0) :
    HasCKP κX0 :=
  HasCKP.of_stratified_step_of_bdry_act bdryU iPush jStar bdryXY iPushXY jStarXY
    κU1 κZ0 κX0 κU0 hexU hexXY
    (connectingHom_baseAction_eq_zero actX actU jStar j1Star bdryU hexU.surjective hex1
      hact_comm)
    hsq1_inl hsq1_inr hsq2 hsq3 hκU1 hκZ0 hκU0

/-- **Finite-filtration `HasCKP` induction**: given a finite sequence of open-closed
decompositions indexed by $i \in \mathrm{Fin}(n + 1)$, if the initial stratum satisfies `HasCKP`
and each successive complement satisfies `HasCKP` while each previous open stage satisfies
`HasHigherCKgP` and exact localization compatibility, then every stage (and in particular the
final stage $n$) satisfies `HasCKP`. -/
theorem HasCKP.of_filtration {n : ℕ}
    {K1 B0 B1 : Type*} [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup B0] [Module ℚ B0] [AddCommGroup B1] [Module ℚ B1]
    {C0X C1X C0XY : Fin (n + 1) → Type*}
    {C0Z C1UY C0ZY : Fin n → Type*}
    [∀ i, AddCommGroup (C0X i)] [∀ i, Module ℚ (C0X i)]
    [∀ i, AddCommGroup (C1X i)] [∀ i, Module ℚ (C1X i)]
    [∀ i, AddCommGroup (C0XY i)] [∀ i, Module ℚ (C0XY i)]
    [∀ i, AddCommGroup (C0Z i)] [∀ i, Module ℚ (C0Z i)]
    [∀ i, AddCommGroup (C1UY i)] [∀ i, Module ℚ (C1UY i)]
    [∀ i, AddCommGroup (C0ZY i)] [∀ i, Module ℚ (C0ZY i)]
    {actX : ∀ i, K1 →ₗ[ℚ] C0X i →ₗ[ℚ] C1X i}
    {actY : K1 →ₗ[ℚ] B0 →ₗ[ℚ] B1}
    (bdry : ∀ i : Fin n, C1X i.castSucc →ₗ[ℚ] C0Z i)
    (iPush : ∀ i : Fin n, C0Z i →ₗ[ℚ] C0X i.succ)
    (jStar : ∀ i : Fin n, C0X i.succ →ₗ[ℚ] C0X i.castSucc)
    (j1Star : ∀ i : Fin n, C1X i.succ →ₗ[ℚ] C1X i.castSucc)
    (bdryXY : ∀ i : Fin n, C1UY i →ₗ[ℚ] C0ZY i)
    (iPushXY : ∀ i : Fin n, C0ZY i →ₗ[ℚ] C0XY i.succ)
    (jStarXY : ∀ i : Fin n, C0XY i.succ →ₗ[ℚ] C0XY i.castSucc)
    (κU1 : ∀ i : Fin n, higherKunnethLHS (actX i.castSucc) actY →ₗ[ℚ] C1UY i)
    (κZ0 : ∀ i : Fin n, (C0Z i ⊗[ℚ] B0) →ₗ[ℚ] C0ZY i)
    (κX0 : ∀ i : Fin (n + 1), (C0X i ⊗[ℚ] B0) →ₗ[ℚ] C0XY i)
    (hbase : HasCKP (κX0 0))
    (hexU : ∀ i : Fin n, IsExactLocalization (bdry i) (iPush i) (jStar i))
    (hexXY : ∀ i : Fin n, IsExactLocalization (bdryXY i) (iPushXY i) (jStarXY i))
    (hex1 : ∀ i : Fin n, Function.Exact (j1Star i) (bdry i))
    (hact_comm : ∀ (i : Fin n) (α : K1) (β : C0X i.succ),
      actX i.castSucc α (jStar i β) = j1Star i (actX i.succ α β))
    (hsq1_inl : ∀ (i : Fin n) (α : C1X i.castSucc) (b : B0),
      bdryXY i (κU1 i (higherKunnethLHS.inl (actX i.castSucc) actY (α ⊗ₜ[ℚ] b))) =
        κZ0 i ((bdry i α) ⊗ₜ[ℚ] b))
    (hsq1_inr : ∀ (i : Fin n) (u : C0X i.castSucc) (b₁ : B1),
      bdryXY i (κU1 i (higherKunnethLHS.inr (actX i.castSucc) actY (u ⊗ₜ[ℚ] b₁))) = 0)
    (hsq2 : ∀ i : Fin n, (iPushXY i).comp (κZ0 i) = (κX0 i.succ).comp ((iPush i).rTensor B0))
    (hsq3 : ∀ i : Fin n,
      (jStarXY i).comp (κX0 i.succ) = (κX0 i.castSucc).comp ((jStar i).rTensor B0))
    (hκU1 : ∀ i : Fin n, HasHigherCKgP (κU1 i))
    (hκZ0 : ∀ i : Fin n, HasCKP (κZ0 i)) :
    ∀ i : Fin (n + 1), HasCKP (κX0 i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact hbase
  | succ j hj =>
    exact HasCKP.of_stratified_step (actX j.succ) (bdry j) (iPush j) (jStar j) (j1Star j)
      (bdryXY j) (iPushXY j) (jStarXY j) (κU1 j) (κZ0 j) (κX0 j.succ) (κX0 j.castSucc)
      (hexU j) (hexXY j) (hex1 j) (hact_comm j) (hsq1_inl j) (hsq1_inr j)
      (hsq2 j) (hsq3 j) (hκU1 j) (hκZ0 j) hj

end StratifiedCKP

/-! ### 5. Finite-group invariant and quotient descent for `HasCKP` and `HasHigherCKgP` -/

section FiniteQuotientDescent

variable (G : Type*) [Group G]

/-- Induced `HasCKP` on $G$-invariants: if $\kappa : (A_X \otimes_{\mathbb{Q}} A_Y)
\to_{\mathbb{Q}} B$ is $G$-equivariant and bijective (`HasCKP κ`), then the restricted map
$(A_X^G \otimes_{\mathbb{Q}} A_Y) \to_{\mathbb{Q}} B^G$ satisfies `HasCKP`. -/
theorem HasCKP.fixedPoints [Finite G] {AX AY B : Type*}
    [AddCommGroup AX] [Module ℚ AX] [DistribMulAction G AX] [SMulCommClass G ℚ AX]
    [AddCommGroup AY] [Module ℚ AY]
    [AddCommGroup B] [Module ℚ B] [DistribMulAction G B] [SMulCommClass G ℚ B]
    {κ : (AX ⊗[ℚ] AY) →ₗ[ℚ] B} (hκ : HasCKP κ)
    (hG : ∀ (g : G) (z : AX ⊗[ℚ] AY), κ (g • z) = g • κ z) :
    HasCKP
      ((κ.comp ((PaperLib.Submodule.fixedPoints (k := ℚ) G AX).subtype.rTensor AY)).codRestrict
        (PaperLib.Submodule.fixedPoints (k := ℚ) G B) fun t g ↦ by
        let incl := (PaperLib.Submodule.fixedPoints (k := ℚ) G AX).subtype
        have hinv : g • incl.rTensor AY t = incl.rTensor AY t := by
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            change (g • (x : AX)) ⊗ₜ[ℚ] y = (x : AX) ⊗ₜ[ℚ] y
            rw [x.2 g]
          | add a b ha hb => simp only [map_add, smul_add, ha, hb]
        rw [LinearMap.comp_apply, ← hG g (incl.rTensor AY t), hinv]) := by
  let incl := (PaperLib.Submodule.fixedPoints (k := ℚ) G AX).subtype
  have hsmul : ∀ (g : G) (x : AX) (y : AY), g • (x ⊗ₜ[ℚ] y) = (g • x) ⊗ₜ[ℚ] y :=
    fun _ _ _ ↦ rfl
  let e := @tensorProductFixedPointsEquivLeft G _ (Fintype.ofFinite G) ℚ AX _ _ _ _ _ _
    AY _ _ _ _ hsmul
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ ht
    have hval : κ (incl.rTensor AY t₁) = κ (incl.rTensor AY t₂) := congrArg Subtype.val ht
    have hsymm : (e.symm t₁ : AX ⊗[ℚ] AY) = (e.symm t₂ : AX ⊗[ℚ] AY) :=
      hκ.injective hval
    exact e.symm.injective (Subtype.ext hsymm)
  · rintro ⟨b, hb⟩
    let eκ := LinearEquiv.ofBijective κ hκ
    let z := eκ.symm b
    have hz : z ∈ PaperLib.Submodule.fixedPoints (k := ℚ) G (AX ⊗[ℚ] AY) := by
      intro g
      apply hκ.injective
      change κ (g • z) = κ z
      rw [hG g z]
      change g • eκ z = eκ z
      simp only [z, eκ.apply_symm_apply, hb g]
    refine ⟨e ⟨z, hz⟩, Subtype.ext ?_⟩
    have hval : incl.rTensor AY (e ⟨z, hz⟩) = z := by
      change (e.symm (e ⟨z, hz⟩) : AX ⊗[ℚ] AY) = z
      rw [e.symm_apply_apply]
    change κ (incl.rTensor AY (e ⟨z, hz⟩)) = b
    rw [hval]
    exact eκ.apply_symm_apply b

/-- **Finite-quotient descent of `HasCKP`**: given finite-quotient pullback/pushforward pairs
$(\pi_{X}^*, \pi_{X,*})$ and $(\pi_B^*, \pi_{B,*})$ satisfying $\pi_*(\pi^* q) = |G| \cdot q$,
if $\kappa_Q : Q_X \otimes_{\mathbb{Q}} A_Y \to_{\mathbb{Q}} Q_B$ intertwines with a bijective
map $\kappa : A_X \otimes_{\mathbb{Q}} A_Y \to_{\mathbb{Q}} B$ via both pullback and
pushforward, then `HasCKP κ` implies `HasCKP κQ`. -/
theorem HasCKP.quotient [Fintype G] {QX AX AY QB B : Type*}
    [AddCommGroup QX] [Module ℚ QX] [AddCommGroup AX] [Module ℚ AX]
    [AddCommGroup AY] [Module ℚ AY] [AddCommGroup QB] [Module ℚ QB]
    [AddCommGroup B] [Module ℚ B]
    (πXStar : QX →ₗ[ℚ] AX) (πXPush : AX →ₗ[ℚ] QX)
    (πBStar : QB →ₗ[ℚ] B) (πBPush : B →ₗ[ℚ] QB)
    (κ : (AX ⊗[ℚ] AY) →ₗ[ℚ] B) (κQ : (QX ⊗[ℚ] AY) →ₗ[ℚ] QB)
    (hpush_pullX : ∀ q : QX, πXPush (πXStar q) = (Fintype.card G : ℚ) • q)
    (hpush_pullB : ∀ q : QB, πBPush (πBStar q) = (Fintype.card G : ℚ) • q)
    (hpull_comm : πBStar.comp κQ = κ.comp (πXStar.rTensor AY))
    (hpush_comm : κQ.comp (πXPush.rTensor AY) = πBPush.comp κ)
    (hκ : HasCKP κ) : HasCKP κQ := by
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinj_rTensor : Function.Injective (πXStar.rTensor AY) := by
    let invX : AX →ₗ[ℚ] QX := (Fintype.card G : ℚ)⁻¹ • πXPush
    have hleft : invX.comp πXStar = LinearMap.id := by
      ext q
      simp [invX, hpush_pullX q, smul_smul, hcard]
    intro u v huv
    have hcomp := congrArg (invX.rTensor AY) huv
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hleft,
      LinearMap.rTensor_id, LinearMap.id_apply, LinearMap.id_apply] at hcomp
    exact hcomp
  refine ⟨?_, ?_⟩
  · intro u v huv
    have hb : πBStar (κQ u) = πBStar (κQ v) := congrArg πBStar huv
    rw [← LinearMap.comp_apply πBStar κQ u, ← LinearMap.comp_apply πBStar κQ v,
      hpull_comm, LinearMap.comp_apply, LinearMap.comp_apply] at hb
    exact hinj_rTensor (hκ.injective hb)
  · have hsurjB : Function.Surjective πBPush :=
      finiteQuotient_pushforward_surjective G πBStar πBPush hpush_pullB
    intro qb
    obtain ⟨t, ht⟩ := (hsurjB.comp hκ.surjective) qb
    refine ⟨(πXPush.rTensor AY) t, ?_⟩
    rw [← LinearMap.comp_apply κQ (πXPush.rTensor AY) t, hpush_comm]
    exact ht

/-- Restriction of a $G$-equivariant base action $K_1 \to C_0 \to C_1$ to $G$-invariants. -/
@[expose]
def baseActionFixedPoints {K1 C0 C1 : Type*} [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C0] [Module ℚ C0] [DistribMulAction G C0] [SMulCommClass G ℚ C0]
    [AddCommGroup C1] [Module ℚ C1] [DistribMulAction G C1] [SMulCommClass G ℚ C1]
    (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1)
    (hactG : ∀ (g : G) (α : K1) (c : C0), g • act α c = act α (g • c)) :
    K1 →ₗ[ℚ] PaperLib.Submodule.fixedPoints (k := ℚ) G C0 →ₗ[ℚ]
      PaperLib.Submodule.fixedPoints (k := ℚ) G C1 where
  toFun α :=
    { toFun c := ⟨act α (c : C0), fun g ↦ by rw [hactG g α (c : C0), c.2 g]⟩
      map_add' _ _ := Subtype.ext (map_add (act α) _ _)
      map_smul' r _ := Subtype.ext (map_smul (act α) r _) }
  map_add' _ _ := by ext c; simp
  map_smul' _ _ := by ext c; simp

/-- Unfolding lemma for `baseActionFixedPoints`. -/
lemma baseActionFixedPoints_def {K1 C0 C1 : Type*} [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C0] [Module ℚ C0] [DistribMulAction G C0] [SMulCommClass G ℚ C0]
    [AddCommGroup C1] [Module ℚ C1] [DistribMulAction G C1] [SMulCommClass G ℚ C1]
    (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1)
    (hactG : ∀ (g : G) (α : K1) (c : C0), g • act α c = act α (g • c)) :
    baseActionFixedPoints G act hactG =
      { toFun α :=
          { toFun c := ⟨act α (c : C0), fun g ↦ by rw [hactG g α (c : C0), c.2 g]⟩
            map_add' _ _ := Subtype.ext (map_add (act α) _ _)
            map_smul' r _ := Subtype.ext (map_smul (act α) r _) }
        map_add' _ _ := by ext c; simp
        map_smul' _ _ := by ext c; simp } := by rfl

/-- Unfolding evaluation of `baseActionFixedPoints`. -/
@[simp, grind =]
theorem coe_baseActionFixedPoints {K1 C0 C1 : Type*} [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C0] [Module ℚ C0] [DistribMulAction G C0] [SMulCommClass G ℚ C0]
    [AddCommGroup C1] [Module ℚ C1] [DistribMulAction G C1] [SMulCommClass G ℚ C1]
    (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1)
    (hactG : ∀ (g : G) (α : K1) (c : C0), g • act α c = act α (g • c))
    (α : K1) (c : PaperLib.Submodule.fixedPoints (k := ℚ) G C0) :
    (baseActionFixedPoints G act hactG α c : C1) = act α (c : C0) := rfl

private lemma avgMap_baseAction_comm [Fintype G] {K1 C0 C1 : Type*}
    [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C0] [Module ℚ C0] [DistribMulAction G C0] [SMulCommClass G ℚ C0]
    [AddCommGroup C1] [Module ℚ C1] [DistribMulAction G C1] [SMulCommClass G ℚ C1]
    (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1)
    (hactG : ∀ (g : G) (α : K1) (c : C0), g • act α c = act α (g • c))
    (α : K1) (c : C0) :
    finiteQuotientAvgMap G ℚ (act α c) =
      baseActionFixedPoints G act hactG α (finiteQuotientAvgMap G ℚ c) := by
  ext
  simp only [coe_finiteQuotientAvgMap, coe_baseActionFixedPoints, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ hactG g α c

/-- Averaging projection on `higherKunnethLHS`, sending `CX1`, `CX0` to their $G$-fixed-point
submodules while keeping $Y$ unchanged. -/
@[expose]
noncomputable def higherKunnethLHSAvgMap [Fintype G] {K1 CX0 CX1 CY0 CY1 : Type*}
    [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup CX0] [Module ℚ CX0] [DistribMulAction G CX0] [SMulCommClass G ℚ CX0]
    [AddCommGroup CX1] [Module ℚ CX1] [DistribMulAction G CX1] [SMulCommClass G ℚ CX1]
    [AddCommGroup CY0] [Module ℚ CY0] [AddCommGroup CY1] [Module ℚ CY1]
    (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1) (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1)
    (hactG : ∀ (g : G) (α : K1) (c : CX0), g • actX α c = actX α (g • c)) :
    higherKunnethLHS actX actY →ₗ[ℚ]
      higherKunnethLHS (baseActionFixedPoints G actX hactG) actY :=
  higherKunnethLHS.lift
    ((higherKunnethLHS.inl (baseActionFixedPoints G actX hactG) actY).comp
      ((finiteQuotientAvgMap G ℚ).rTensor CY0))
    ((higherKunnethLHS.inr (baseActionFixedPoints G actX hactG) actY).comp
      ((finiteQuotientAvgMap G ℚ).rTensor CY1))
    fun α βX βY ↦ by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
        avgMap_baseAction_comm G actX hactG α βX, higherKunnethLHS.inl_actX_eq_inr_actY]

/-- Induced `HasHigherCKgP` on $G$-invariants: if `κ₁` satisfies `HasHigherCKgP` and
intertwines with `κ₁G` via averaging, then `κ₁G` satisfies `HasHigherCKgP`. -/
theorem HasHigherCKgP.fixedPoints [Fintype G] {K1 CX0 CX1 CY0 CY1 CXY1 : Type*}
    [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup CX0] [Module ℚ CX0] [DistribMulAction G CX0] [SMulCommClass G ℚ CX0]
    [AddCommGroup CX1] [Module ℚ CX1] [DistribMulAction G CX1] [SMulCommClass G ℚ CX1]
    [AddCommGroup CY0] [Module ℚ CY0] [AddCommGroup CY1] [Module ℚ CY1]
    [AddCommGroup CXY1] [Module ℚ CXY1] [DistribMulAction G CXY1] [SMulCommClass G ℚ CXY1]
    {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1} {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    (hactG : ∀ (g : G) (α : K1) (c : CX0), g • actX α c = actX α (g • c))
    (κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1)
    (κ₁G : higherKunnethLHS (baseActionFixedPoints G actX hactG) actY →ₗ[ℚ]
      PaperLib.Submodule.fixedPoints (k := ℚ) G CXY1)
    (hcomm : κ₁G.comp (higherKunnethLHSAvgMap G actX actY hactG) =
      (finiteQuotientAvgMap G ℚ).comp κ₁)
    (hκ₁ : HasHigherCKgP κ₁) : HasHigherCKgP κ₁G := by
  intro y
  obtain ⟨x, hx⟩ := hκ₁ (y : CXY1)
  refine ⟨higherKunnethLHSAvgMap G actX actY hactG x, ?_⟩
  rw [← LinearMap.comp_apply κ₁G _ x, hcomm, LinearMap.comp_apply, hx,
    finiteQuotientAvgMap_subtype]

omit G in
/-- **Finite-quotient descent of `HasHigherCKgP`**: if pushforwards on $C_{X,0}$, $C_{X,1}$,
and $C_{XY,1}$ commute with base actions and intertwine with $\kappa_1$ and $\kappa_Q$, then
`HasHigherCKgP κ₁` implies `HasHigherCKgP κQ`. -/
theorem HasHigherCKgP.quotient {K1 QX0 QX1 CX0 CX1 CY0 CY1 QXY1 CXY1 : Type*}
    [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup QX0] [Module ℚ QX0] [AddCommGroup QX1] [Module ℚ QX1]
    [AddCommGroup CX0] [Module ℚ CX0] [AddCommGroup CX1] [Module ℚ CX1]
    [AddCommGroup CY0] [Module ℚ CY0] [AddCommGroup CY1] [Module ℚ CY1]
    [AddCommGroup QXY1] [Module ℚ QXY1] [AddCommGroup CXY1] [Module ℚ CXY1]
    {actQ : K1 →ₗ[ℚ] QX0 →ₗ[ℚ] QX1} {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    (π0Push : CX0 →ₗ[ℚ] QX0) (π1Push : CX1 →ₗ[ℚ] QX1)
    (πXYPush : CXY1 →ₗ[ℚ] QXY1)
    (κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1)
    (κQ : higherKunnethLHS actQ actY →ₗ[ℚ] QXY1)
    (hact : ∀ (α : K1) (x : CX0), π1Push (actX α x) = actQ α (π0Push x))
    (hcomm : κQ.comp (higherKunnethLHS.map π0Push π1Push LinearMap.id LinearMap.id
      hact (fun _ _ ↦ rfl)) = πXYPush.comp κ₁)
    (hsurjXY : Function.Surjective πXYPush) (hκ₁ : HasHigherCKgP κ₁) :
    HasHigherCKgP κQ := by
  intro q
  obtain ⟨z, hz⟩ := (hsurjXY.comp hκ₁) q
  refine ⟨higherKunnethLHS.map π0Push π1Push LinearMap.id LinearMap.id
    hact (fun _ _ ↦ rfl) z, ?_⟩
  exact (LinearMap.congr_fun hcomm z).trans hz

end FiniteQuotientDescent

/-! ### 6. Pullback kernel non-increasing lemma -/

section PullbackKernel

/-- **Pullback kernel non-increasing lemma**: if $F'(\alpha) - \pi^*(F(\alpha)) = i_*(\beta)$,
$\pi_*(\psi \cdot i_*(\beta)) = 0$, and $\pi_*(\psi \cdot \pi^*(\gamma)) = c \cdot \gamma$
with $c \ne 0$ in $\mathbb{Q}$, then $F'(\alpha) = 0 \implies F(\alpha) = 0$. -/
theorem pullback_kernel_nonincreasing {A B B' Z : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup B'] [Module ℚ B']
    [AddCommGroup Z] [Module ℚ Z]
    (F : A → B) (F' : A → B') (πStar : B →ₗ[ℚ] B') (iPush : Z →ₗ[ℚ] B')
    (mulPsi : B' →ₗ[ℚ] B') (πPush : B' →ₗ[ℚ] B) (c : ℚ) (hc : c ≠ 0)
    (α : A) (β : Z)
    (hdiff : F' α - πStar (F α) = iPush β)
    (hvanish : πPush (mulPsi (iPush β)) = 0)
    (hproj : πPush (mulPsi (πStar (F α))) = c • F α)
    (hzero : F' α = 0) : F α = 0 := by
  have hi : iPush β = -πStar (F α) := by
    rw [← hdiff, hzero, zero_sub]
  have hpush : πPush (mulPsi (-πStar (F α))) = 0 := by
    rw [← hi]; exact hvanish
  rw [map_neg, map_neg, hproj, neg_eq_zero] at hpush
  exact (smul_eq_zero_iff_right hc).mp hpush

/-- Kernel inclusion form of `pullback_kernel_nonincreasing`: $\ker F' \le \ker F$. -/
theorem ker_le_ker_of_pullback_kernel_nonincreasing {A B B' Z : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup B'] [Module ℚ B'] [AddCommGroup Z] [Module ℚ Z]
    (F : A →ₗ[ℚ] B) (F' : A →ₗ[ℚ] B') (πStar : B →ₗ[ℚ] B')
    (iPush : Z →ₗ[ℚ] B') (mulPsi : B' →ₗ[ℚ] B') (πPush : B' →ₗ[ℚ] B)
    (c : ℚ) (hc : c ≠ 0)
    (hdiff : ∀ α : A, ∃ β : Z,
      F' α - πStar (F α) = iPush β ∧ πPush (mulPsi (iPush β)) = 0)
    (hproj : ∀ γ : B, πPush (mulPsi (πStar γ)) = c • γ) :
    LinearMap.ker F' ≤ LinearMap.ker F := by
  intro α hα
  obtain ⟨β, hβ, hvan⟩ := hdiff α
  exact pullback_kernel_nonincreasing F F' πStar iPush mulPsi πPush c hc α β hβ hvan
    (hproj (F α)) hα

/-- Injectivity form of `pullback_kernel_nonincreasing`: injectivity of $F$ implies
injectivity of $F'$. -/
theorem injective_of_pullback_kernel_nonincreasing {A B B' Z : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup B'] [Module ℚ B'] [AddCommGroup Z] [Module ℚ Z]
    (F : A →ₗ[ℚ] B) (F' : A →ₗ[ℚ] B') (πStar : B →ₗ[ℚ] B')
    (iPush : Z →ₗ[ℚ] B') (mulPsi : B' →ₗ[ℚ] B') (πPush : B' →ₗ[ℚ] B)
    (c : ℚ) (hc : c ≠ 0)
    (hdiff : ∀ α : A, ∃ β : Z,
      F' α - πStar (F α) = iPush β ∧ πPush (mulPsi (iPush β)) = 0)
    (hproj : ∀ γ : B, πPush (mulPsi (πStar γ)) = c • γ)
    (hF : Function.Injective F) : Function.Injective F' := by
  rw [injective_iff_map_eq_zero] at hF ⊢
  intro α hα
  exact hF α (ker_le_ker_of_pullback_kernel_nonincreasing F F' πStar iPush mulPsi πPush
    c hc hdiff hproj hα)

end PullbackKernel

/-! ### 7. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `HasCKgP.prod_tensor` on $\mathbb{Q}$. -/
theorem hasCKgP_prod_rat :
    HasCKgP ((TensorProduct.lid ℚ ℚ).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) :=
  HasCKgP.prod_tensor (TensorProduct.lid ℚ ℚ).toLinearMap
    Function.surjective_id Function.surjective_id (TensorProduct.lid ℚ ℚ).surjective

/-- Positive `[Nontrivial]` witness for `HasCKP.of_stratified_step`: decomposing
$C_{X,0} = \mathbb{Q} \times \mathbb{Q}$ into closed $C_{Z,0} = \mathbb{Q}$ and open
$C_{U,0} = \mathbb{Q}$ over $B_0 = \mathbb{Q}$, with $C_{U,1} = \mathbb{Q}$. -/
theorem hasCKP_of_stratified_step_rat :
    HasCKP ((TensorProduct.rid ℚ (ℚ × ℚ)).toLinearMap) := by
  let eQ : (ℚ ⊗[ℚ] ℚ) ≃ₗ[ℚ] ℚ := TensorProduct.rid ℚ ℚ
  let eProd : ((ℚ × ℚ) ⊗[ℚ] ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    TensorProduct.rid ℚ (ℚ × ℚ)
  let actX : ℚ →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
    (LinearMap.llcomp ℚ (ℚ × ℚ) (ℚ × ℚ) ℚ (LinearMap.snd ℚ ℚ ℚ)).comp
      (LinearMap.lsmul ℚ (ℚ × ℚ))
  let actU : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ := LinearMap.lsmul ℚ ℚ
  let eLHS : higherKunnethLHS actU actU ≃ₗ[ℚ] ℚ := by
    have hinj : Function.Injective (baseActionMap actU) := by
      have heq : baseActionMap actU = (TensorProduct.lid ℚ ℚ).toLinearMap :=
        TensorProduct.ext' fun _ _ ↦ rfl
      rw [heq]; exact (TensorProduct.lid ℚ ℚ).injective
    exact (higherKunnethLHSEquivRight actU actU
      subsingleton_indecomposableHigherChow_rat hinj).trans (TensorProduct.lid ℚ ℚ)
  have hex : IsExactLocalization (0 : ℚ →ₗ[ℚ] ℚ)
      (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) := isExactLocalization_rat
  refine HasCKP.of_stratified_step actX
    (0 : ℚ →ₗ[ℚ] ℚ) (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
    (0 : ℚ →ₗ[ℚ] ℚ) (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
    eLHS.toLinearMap eQ.toLinearMap eProd.toLinearMap eQ.toLinearMap
    hex hex (fun α ↦ ⟨fun _ ↦ ⟨α, rfl⟩, fun _ ↦ rfl⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    (TensorProduct.ext' fun a q ↦ by simp [eQ, eProd])
    (TensorProduct.ext' fun ⟨_, b⟩ q ↦ by simp [eQ, eProd])
    eLHS.surjective eQ.bijective eQ.bijective

/-- Positive `[Nontrivial]` witness for `HasCKP.quotient` using the coordinate-swap
quotient $(\mathbb{Q}^2)^{\mathfrak{S}_2} \simeq \mathbb{Q}$. -/
theorem hasCKP_quotient_finTwo :
    HasCKP (TensorProduct.rid ℚ ℚ).toLinearMap := by
  let πStar : ℚ →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun q _ := q, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let πPush : (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun v := v 0 + v 1, map_add' u v := by dsimp; ring,
      map_smul' c v := by dsimp; ring }
  have hpp : ∀ q : ℚ, πPush (πStar q) = (Fintype.card (Equiv.Perm (Fin 2)) : ℚ) • q :=
    fun q ↦ by
      simp only [πPush, πStar, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_perm,
        Fintype.card_fin, Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul]; ring
  refine HasCKP.quotient (Equiv.Perm (Fin 2)) πStar πPush πStar πPush
    (TensorProduct.rid ℚ (Fin 2 → ℚ)).toLinearMap (TensorProduct.rid ℚ ℚ).toLinearMap
    hpp hpp ?_ ?_ (TensorProduct.rid ℚ (Fin 2 → ℚ)).bijective
  · apply TensorProduct.ext'
    intro q r
    ext _
    simp [πStar]
  · apply TensorProduct.ext'
    intro v r
    simp [πPush]; ring

/-- Positive `[Nontrivial]` witness for `pullback_kernel_nonincreasing` with $c = 2$ and
nontrivial boundary term $\beta = \alpha$. -/
theorem pullback_kernel_nonincreasing_rat (α : ℚ)
    (h : (α, α) = (0 : ℚ × ℚ)) : α = 0 := by
  let mulPsi : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun p := (2 * p.1, 0), map_add' u v := by ext <;> simp [mul_add],
      map_smul' c v := by ext <;> simp [mul_left_comm] }
  exact pullback_kernel_nonincreasing id (fun x : ℚ ↦ (x, x))
    (LinearMap.inl ℚ ℚ ℚ) (LinearMap.inr ℚ ℚ ℚ) mulPsi
    (LinearMap.fst ℚ ℚ ℚ) 2 (by norm_num) α α
    (by ext <;> simp) (by simp [mulPsi]) (by simp [mulPsi, smul_eq_mul]) h

/-- Negative `[Nontrivial]` witness showing the condition $c \ne 0$ in
`pullback_kernel_nonincreasing` cannot be dropped: when $c = 0$, $F'(\alpha) = 0$ does not
imply $F(\alpha) = 0$. -/
theorem not_pullback_kernel_nonincreasing_zero :
    ∃ (F : ℚ → ℚ) (F' : ℚ → ℚ × ℚ) (πStar : ℚ →ₗ[ℚ] ℚ × ℚ)
      (iPush : ℚ →ₗ[ℚ] ℚ × ℚ) (mulPsi : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))
      (πPush : (ℚ × ℚ) →ₗ[ℚ] ℚ) (α β : ℚ),
      F' α - πStar (F α) = iPush β ∧ πPush (mulPsi (iPush β)) = 0 ∧
        πPush (mulPsi (πStar (F α))) = (0 : ℚ) • F α ∧ F' α = 0 ∧ F α ≠ 0 :=
  ⟨id, fun _ ↦ (0, 0), LinearMap.inl ℚ ℚ ℚ, LinearMap.inl ℚ ℚ ℚ,
    0, LinearMap.fst ℚ ℚ ℚ, 1, -1,
    by simp, by simp, by simp, rfl, one_ne_zero⟩

end Witnesses
end PaperLib.AlgebraicGeometry.HigherChow
