module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Graded Bialgebras, Graded Hopf Algebras, and Locally Finite Graded Duals

Over a commutative semiring $k$, we formalize $\mathbb{N}$-graded bialgebras
(`Bialgebra.IsGraded`), $\mathbb{N}$-graded Hopf algebras (`HopfAlgebra.IsGraded`), locally
finite $\mathbb{N}$-gradings (`Bialgebra.IsLocallyFiniteGraded`), the homogeneous projection maps
`Bialgebra.gradedProj`, the graded dual $k$-algebra `Bialgebra.GradedDual k ℋ`
($\bigoplus_{n \in \mathbb{N}} (\mathscr{H}_n)^*$), and its canonical evaluation pairing and
embedding into `TauCeti.ConvolutionDual k H`.

## Main declarations

- `Bialgebra.IsGraded`, `Bialgebra.isGraded_iff`, `Bialgebra.IsGraded.of_isConnectedGraded`,
  `Bialgebra.IsLocallyFiniteGraded`, `Bialgebra.isLocallyFiniteGraded_iff`,
  `Bialgebra.IsLocallyFiniteGraded.of_forall_finite`,
  `Bialgebra.IsLocallyFiniteGraded.module_finite`, `HopfAlgebra.IsGraded`,
  `HopfAlgebra.isGraded_iff`, `HopfAlgebra.IsGraded.of_isConnectedGraded`, `Bialgebra.gradedProj`.
- `Bialgebra.GradedDual`, `Bialgebra.GradedDual.toDirectSumLinearEquiv`,
  `Bialgebra.GradedDual.lof`, `Bialgebra.GradedDual.proj`, `Bialgebra.GradedDual.pieceSubmodule`,
  `Bialgebra.GradedDual.pieceEquiv`, `Bialgebra.GradedDual.isInternal_pieceSubmodule`,
  `Bialgebra.GradedDual.pairing`, `Bialgebra.GradedDual.pairing_injective`,
  `Bialgebra.GradedDual.eq_zero_of_forall_pairing_eq_zero`.
- `Bialgebra.GradedDual.toConvDual`, `Bialgebra.GradedDual.instSemiring`,
  `Bialgebra.GradedDual.instAlgebra`, `Bialgebra.GradedDual.instRing`,
  `Bialgebra.GradedDual.instGradedAlgebra`, `Bialgebra.GradedDual.commSemiringOfIsCocomm`,
  `Bialgebra.GradedDual.commRingOfIsCocomm`.
-/

public section

open scoped Coalgebra DirectSum TensorProduct
open WithConv

universe u v

/-! ### 1. Graded bialgebras, graded Hopf algebras, local finiteness, and projections -/

namespace Bialgebra

section GradedPredicates

variable (R : Type u) {B : Type v} [CommSemiring R] [Semiring B] [Bialgebra R B]

/-- An $\mathbb{N}$-graded $R$-bialgebra `(B, ℬ)`: counit vanishes off degree `0`, and
comultiplication maps `ℬ n` into the antidiagonal tensor sum `∑_{p + q = n} im(ℬ p ⊗ ℬ q)`. -/
class IsGraded (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] : Prop where
  /-- Homogeneous elements of nonzero degree have counit `0`. -/
  counit_eq_zero_of_ne_zero :
    ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃x : B⦄, x ∈ ℬ n → Coalgebra.counit (R := R) x = 0
  /-- Comultiplication maps `ℬ n` into the antidiagonal tensor sum. -/
  comul_mem_antidiagonal : ∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ ℬ n →
    Coalgebra.comul (R := R) x ∈
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype)

/-- Two-axiom characterization of `Bialgebra.IsGraded`. -/
@[grind =] theorem isGraded_iff (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] :
    IsGraded R ℬ ↔
      (∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃x : B⦄, x ∈ ℬ n → Coalgebra.counit (R := R) x = 0) ∧
      (∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ ℬ n →
        Coalgebra.comul (R := R) x ∈
          ∑ ij ∈ Finset.antidiagonal n,
            LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end GradedPredicates

section ConnectedGradedToGraded

variable {R : Type u} {B : Type v} [CommRing R] [Ring B] [Bialgebra R B]
variable (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]

/-- Every connected $\mathbb{N}$-graded $R$-bialgebra is a graded $R$-bialgebra. -/
instance IsGraded.of_isConnectedGraded [IsConnectedGraded R ℬ] : IsGraded R ℬ where
  counit_eq_zero_of_ne_zero _ hn _ hx :=
    IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.pos_of_ne_zero hn) hx
  comul_mem_antidiagonal _ _ hx := IsConnectedGraded.comul_mem_antidiagonal (ℬ := ℬ) hx

end ConnectedGradedToGraded

section LocallyFiniteGraded

variable (k : Type u) {B : Type v} [CommSemiring k] [AddCommMonoid B] [Module k B]

/-- An $\mathbb{N}$-graded module `(B, ℬ)` is locally finite if every homogeneous component
`ℬ n` is a finitely generated `k`-module. -/
class IsLocallyFiniteGraded (ℬ : ℕ → Submodule k B) : Prop where
  /-- Every homogeneous degree component `ℬ n` is finitely generated over `k`. -/
  finite_piece (n : ℕ) : Module.Finite k (ℬ n)

/-- Pointwise finite-generation characterization of `Bialgebra.IsLocallyFiniteGraded`. -/
@[grind =] theorem isLocallyFiniteGraded_iff (ℬ : ℕ → Submodule k B) :
    IsLocallyFiniteGraded k ℬ ↔ ∀ n : ℕ, Module.Finite k (ℬ n) :=
  ⟨fun h n ↦ h.finite_piece n, fun h ↦ ⟨h⟩⟩

/-- Construct `IsLocallyFiniteGraded` from a degreewise `Module.Finite` family. -/
theorem IsLocallyFiniteGraded.of_forall_finite {ℬ : ℕ → Submodule k B}
    (h : ∀ n : ℕ, Module.Finite k (ℬ n)) : IsLocallyFiniteGraded k ℬ := ⟨h⟩

/-- Extract `Module.Finite k (ℬ n)` from `[IsLocallyFiniteGraded k ℬ]`. -/
theorem IsLocallyFiniteGraded.module_finite {ℬ : ℕ → Submodule k B}
    [IsLocallyFiniteGraded k ℬ] (n : ℕ) : Module.Finite k (ℬ n) :=
  IsLocallyFiniteGraded.finite_piece n

end LocallyFiniteGraded

section GradedProj

variable {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Algebra k H]
variable (ℋ : ℕ → Submodule k H) [GradedAlgebra ℋ]

/-- Canonical $k$-linear projection onto the degree-`n` homogeneous piece `ℋ n` of an
$\mathbb{N}$-graded $k$-algebra `(H, ℋ)`. -/
def gradedProj (n : ℕ) : H →ₗ[k] ℋ n :=
  DFinsupp.lapply n ∘ₗ (DirectSum.decomposeLinearEquiv ℋ).toLinearMap

/-- Unfolding equation for `Bialgebra.gradedProj`. -/
theorem gradedProj_def (n : ℕ) :
    gradedProj ℋ n = DFinsupp.lapply n ∘ₗ (DirectSum.decomposeLinearEquiv ℋ).toLinearMap := (rfl)

/-- Evaluating `Bialgebra.gradedProj ℋ n` returns the `n`-th homogeneous component. -/
@[simp, grind =] theorem gradedProj_apply (n : ℕ) (x : H) :
    gradedProj ℋ n x = DirectSum.decompose ℋ x n := (rfl)

/-- Coerced homogeneous projection of `x ∈ ℋ m` into `H`. -/
theorem coe_gradedProj_of_mem {n m : ℕ} {x : H} (hx : x ∈ ℋ m) :
    (gradedProj ℋ n x : H) = if m = n then x else 0 := by
  rw [gradedProj_apply, DirectSum.decompose_of_mem ℋ hx]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [DirectSum.of_eq_of_ne m n _ (Ne.symm hmn), ZeroMemClass.coe_zero]; simp [hmn]

/-- On `x ∈ ℋ n`, `gradedProj ℋ n x` returns `⟨x, hx⟩`. -/
theorem gradedProj_self {n : ℕ} {x : H} (hx : x ∈ ℋ n) :
    gradedProj ℋ n x = ⟨x, hx⟩ :=
  Subtype.ext (by rw [gradedProj_apply, DirectSum.decompose_of_mem_same ℋ hx])

/-- On `x ∈ ℋ m` with `m ≠ n`, `gradedProj ℋ n x` vanishes. -/
theorem gradedProj_of_mem_ne {m n : ℕ} (h : m ≠ n) {x : H} (hx : x ∈ ℋ m) :
    gradedProj ℋ n x = 0 :=
  Subtype.ext (by rw [coe_gradedProj_of_mem ℋ hx]; simp [h])

end GradedProj

end Bialgebra

namespace HopfAlgebra

section GradedHopf

variable (R : Type u) {H : Type v} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- An $\mathbb{N}$-graded $R$-Hopf algebra `(H, ℋ)`: a graded $R$-bialgebra whose antipode
preserves each homogeneous component `ℋ n`. -/
class IsGraded (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] : Prop extends
    Bialgebra.IsGraded R ℋ where
  /-- The antipode maps `ℋ n` into `ℋ n` for every `n : ℕ`. -/
  antipode_mem : ∀ ⦃n : ℕ⦄ ⦃x : H⦄, x ∈ ℋ n → HopfAlgebra.antipode R x ∈ ℋ n

/-- Two-part characterization of `HopfAlgebra.IsGraded`. -/
@[grind =] theorem isGraded_iff (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] :
    IsGraded R ℋ ↔ Bialgebra.IsGraded R ℋ ∧
      (∀ ⦃n : ℕ⦄ ⦃x : H⦄, x ∈ ℋ n → HopfAlgebra.antipode R x ∈ ℋ n) :=
  ⟨fun h ↦ ⟨h.toIsGraded, h.antipode_mem⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

end GradedHopf

section ConnectedGradedHopf

open Bialgebra

private lemma sum_submodule_le_of_mem {R B ι : Type*} [CommRing R] [AddCommMonoid B] [Module R B]
    {s : Finset ι} {F : ι → Submodule R B} {N : Submodule R B}
    (hF : ∀ i ∈ s, F i ≤ N) : ∑ i ∈ s, F i ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma augEnd_mem_of_isConnectedGraded {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]
    (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] [IsConnectedGraded R ℋ]
    {n : ℕ} {x : H} (hx : x ∈ ℋ n) : augEnd R H x ∈ ℋ n := by
  rw [augEnd_apply]
  cases n with
  | zero =>
    refine sub_mem hx ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
  | succ k =>
    rw [IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℋ) (Nat.succ_pos k) hx, map_zero,
      sub_zero]
    exact hx

private lemma augEndConvPow_mem_of_isConnectedGraded {R H : Type*} [CommRing R] [Ring H]
    [Bialgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] [IsConnectedGraded R ℋ] :
    ∀ (m n : ℕ) {x : H}, x ∈ ℋ n → augEndConvPow R H m x ∈ ℋ n
  | 0, n, x, hx => by
    cases n with
    | zero =>
      rw [augEndConvPow_zero_apply, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
    | succ k =>
      rw [augEndConvPow_zero_apply,
        IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℋ) (Nat.succ_pos k) hx, map_zero]
      exact Submodule.zero_mem _
  | m + 1, n, x, hx => by
    rw [augEndConvPow_succ]
    let f : H ⊗[R] H →ₗ[R] H :=
      LinearMap.mul' R H ∘ₗ _root_.TensorProduct.map (augEnd R H) (augEndConvPow R H m)
    change f (Coalgebra.comul x) ∈ ℋ n
    have hmem : Coalgebra.comul (R := R) x ∈
        ∑ ij ∈ Finset.antidiagonal n,
          LinearMap.range (_root_.TensorProduct.map (ℋ ij.1).subtype (ℋ ij.2).subtype) :=
      IsConnectedGraded.comul_mem_antidiagonal (ℬ := ℋ) hx
    have hle : ∑ ij ∈ Finset.antidiagonal n,
          LinearMap.range (_root_.TensorProduct.map (ℋ ij.1).subtype (ℋ ij.2).subtype) ≤
        Submodule.comap f (ℋ n) := by
      refine sum_submodule_le_of_mem fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rintro _ ⟨t, rfl⟩
      rw [Submodule.mem_comap]
      induction t using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        simp only [f, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
          Submodule.subtype_apply, LinearMap.mul'_apply]
        have hu : augEnd R H u.1 ∈ ℋ ij.1 := augEnd_mem_of_isConnectedGraded ℋ u.2
        have hv : augEndConvPow R H m v.1 ∈ ℋ ij.2 :=
          augEndConvPow_mem_of_isConnectedGraded ℋ m ij.2 v.2
        exact hij ▸ SetLike.GradedMul.mul_mem hu hv
      | add _ _ hz₁ hz₂ =>
        rw [map_add, map_add]
        exact add_mem hz₁ hz₂
    exact hle hmem

/-- Every connected $\mathbb{N}$-graded $R$-Hopf algebra is automatically a graded Hopf
algebra. -/
instance IsGraded.of_isConnectedGraded {R : Type u} {H : Type v} [CommRing R] [Ring H]
    [instH : HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [IsConnectedGraded R ℋ] : IsGraded R ℋ where
  antipode_mem n x hx := by
    let _ : IsTakeuchiConilpotent R H := IsConnectedGraded.isTakeuchiConilpotent ℋ
    have heq : instH = hopfAlgebraOfTakeuchiConilpotent R H :=
      eq_hopfAlgebraOfTakeuchiConilpotent instH rfl
    have hant : HopfAlgebra.antipode R x = takeuchiAntipode R H x := by
      simpa using congrArg
        (fun (i : HopfAlgebra R H) ↦ @HopfAlgebra.antipode R H _ _ i.toHopfAlgebraStruct x) heq
    rw [hant, takeuchiAntipode_def]
    exact sum_mem fun m _ ↦
      zsmul_mem (augEndConvPow_mem_of_isConnectedGraded ℋ m n hx) ((-1 : ℤ) ^ m)

end ConnectedGradedHopf

end HopfAlgebra

/-! ### 2. `Bialgebra.GradedDual`, direct-sum linear API, and canonical evaluation pairing -/

namespace Bialgebra

section Carrier

/-- The graded dual $\bigoplus_{n \in \mathbb{N}} (\mathscr{H}_n)^*$ of an
$\mathbb{N}$-graded `k`-module `(H, ℋ)`. -/
structure GradedDual (k : Type u) {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H]
    (ℋ : ℕ → Submodule k H) : Type (max u v) where
  /-- Wraps a direct sum of homogeneous linear functionals into `Bialgebra.GradedDual`. -/
  ofDirectSum ::
  /-- Unwraps `Bialgebra.GradedDual k ℋ` to `⨁ n : ℕ, Module.Dual k (ℋ n)`. -/
  toDirectSum : ⨁ n : ℕ, Module.Dual k (ℋ n)

namespace GradedDual

section ModuleAPI

variable {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H]
variable {ℋ : ℕ → Submodule k H}

/-- Extensionality for `Bialgebra.GradedDual` via `toDirectSum`. -/
@[ext] theorem ext {f g : GradedDual k ℋ} (h : f.toDirectSum = g.toDirectSum) : f = g := by
  cases f; cases g; congr

private lemma toDirectSum_injective :
    Function.Injective (toDirectSum : GradedDual k ℋ → ⨁ n : ℕ, Module.Dual k (ℋ n)) :=
  fun _ _ h ↦ ext h

/-- Injectivity equivalence for `toDirectSum`. -/
@[simp, grind =] theorem toDirectSum_inj {f g : GradedDual k ℋ} :
    f.toDirectSum = g.toDirectSum ↔ f = g :=
  toDirectSum_injective.eq_iff

/-- Additive commutative monoid structure on `Bialgebra.GradedDual k ℋ`. -/
instance instAddCommMonoid : AddCommMonoid (GradedDual k ℋ) where
  zero := ofDirectSum 0
  add f g := ofDirectSum (f.toDirectSum + g.toDirectSum)
  nsmul n f := ofDirectSum (n • f.toDirectSum)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- Module structure on `Bialgebra.GradedDual k ℋ`. -/
instance instModule : Module k (GradedDual k ℋ) where
  smul r f := ofDirectSum (r • f.toDirectSum)
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Zero in `GradedDual k ℋ` unwraps to `0`. -/
@[simp, grind =] theorem toDirectSum_zero : (0 : GradedDual k ℋ).toDirectSum = 0 := (rfl)

/-- Addition in `GradedDual k ℋ` unwraps to addition. -/
@[simp, grind =] theorem toDirectSum_add (f g : GradedDual k ℋ) :
    (f + g).toDirectSum = f.toDirectSum + g.toDirectSum := (rfl)

/-- Scalar multiplication in `GradedDual k ℋ` unwraps to scalar multiplication. -/
@[simp, grind =] theorem toDirectSum_smul (r : k) (f : GradedDual k ℋ) :
    (r • f).toDirectSum = r • f.toDirectSum := (rfl)

variable (k ℋ) in
/-- Canonical `k`-linear equivalence `GradedDual k ℋ ≃ₗ[k] ⨁ n : ℕ, Module.Dual k (ℋ n)`. -/
def toDirectSumLinearEquiv : GradedDual k ℋ ≃ₗ[k] ⨁ n : ℕ, Module.Dual k (ℋ n) where
  toFun := toDirectSum
  invFun := ofDirectSum
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `toDirectSumLinearEquiv`. -/
@[simp, grind =] theorem toDirectSumLinearEquiv_apply (f : GradedDual k ℋ) :
    toDirectSumLinearEquiv k ℋ f = f.toDirectSum := (rfl)

/-- Inverse evaluation of `toDirectSumLinearEquiv`. -/
@[simp, grind =] theorem toDirectSumLinearEquiv_symm_apply
    (x : ⨁ n : ℕ, Module.Dual k (ℋ n)) :
    (toDirectSumLinearEquiv k ℋ).symm x = ofDirectSum x := (rfl)

variable (k ℋ) in
/-- Inclusion of degree-`n` duals `Module.Dual k (ℋ n) →ₗ[k] GradedDual k ℋ`. -/
def lof (n : ℕ) : Module.Dual k (ℋ n) →ₗ[k] GradedDual k ℋ :=
  (toDirectSumLinearEquiv k ℋ).symm.toLinearMap ∘ₗ
    DirectSum.lof k ℕ (fun m ↦ Module.Dual k (ℋ m)) n

/-- Unfolding equation for `Bialgebra.GradedDual.lof`. -/
theorem lof_def (n : ℕ) :
    lof k ℋ n = (toDirectSumLinearEquiv k ℋ).symm.toLinearMap ∘ₗ
      DirectSum.lof k ℕ (fun m ↦ Module.Dual k (ℋ m)) n := (rfl)

/-- Unwrapping `lof k ℋ n φ` yields `DirectSum.lof k ℕ _ n φ`. -/
@[simp, grind =] theorem toDirectSum_lof (n : ℕ) (φ : Module.Dual k (ℋ n)) :
    (lof k ℋ n φ).toDirectSum = DirectSum.lof k ℕ (fun m ↦ Module.Dual k (ℋ m)) n φ := (rfl)

variable (k ℋ) in
/-- Projection onto the degree-`n` dual component `GradedDual k ℋ →ₗ[k] Module.Dual k (ℋ n)`. -/
def proj (n : ℕ) : GradedDual k ℋ →ₗ[k] Module.Dual k (ℋ n) :=
  DFinsupp.lapply n ∘ₗ (toDirectSumLinearEquiv k ℋ).toLinearMap

/-- Unfolding equation for `Bialgebra.GradedDual.proj`. -/
theorem proj_def (n : ℕ) :
    proj k ℋ n = DFinsupp.lapply n ∘ₗ (toDirectSumLinearEquiv k ℋ).toLinearMap := (rfl)

/-- Evaluating `proj k ℋ n f` returns the `n`-th direct-sum coordinate of `f.toDirectSum`. -/
@[simp, grind =] theorem proj_apply (n : ℕ) (f : GradedDual k ℋ) :
    proj k ℋ n f = f.toDirectSum n := (rfl)

/-- Projection of `lof k ℋ n φ` at degree `n` recovers `φ`. -/
@[grind =] theorem proj_lof_same (n : ℕ) (φ : Module.Dual k (ℋ n)) :
    proj k ℋ n (lof k ℋ n φ) = φ := by
  simp [proj_apply, toDirectSum_lof]

/-- Projection of `lof k ℋ m φ` at degree `n ≠ m` vanishes. -/
@[grind =] theorem proj_lof_of_ne {m n : ℕ} (h : m ≠ n) (φ : Module.Dual k (ℋ m)) :
    proj k ℋ n (lof k ℋ m φ) = 0 := by
  rw [proj_apply, toDirectSum_lof, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne (β := fun i ↦ Module.Dual k (ℋ i)) m n φ (Ne.symm h)

/-- Induction principle on `GradedDual k ℋ` via finite sums of homogeneous `lof` elements. -/
@[elab_as_elim] theorem induction_on {motive : GradedDual k ℋ → Prop} (f : GradedDual k ℋ)
    (hzero : motive 0)
    (hlof : ∀ (n : ℕ) (φ : Module.Dual k (ℋ n)), motive (lof k ℋ n φ))
    (hadd : ∀ f₁ f₂, motive f₁ → motive f₂ → motive (f₁ + f₂)) : motive f := by
  rcases f with ⟨x⟩
  induction x using DirectSum.induction_on with
  | zero => exact hzero
  | of n φ => exact hlof n φ
  | add _ _ hx₁ hx₂ => exact hadd _ _ hx₁ hx₂

/-- Linear map extensionality on `GradedDual k ℋ` via homogeneous generators `lof`. -/
@[ext] theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {F G : GradedDual k ℋ →ₗ[k] M}
    (h : ∀ (n : ℕ) (φ : Module.Dual k (ℋ n)), F (lof k ℋ n φ) = G (lof k ℋ n φ)) :
    F = G := LinearMap.ext fun f ↦ by
  induction f using induction_on with
  | hzero => simp
  | hlof n φ => exact h n φ
  | hadd f₁ f₂ hf₁ hf₂ => rw [map_add, map_add, hf₁, hf₂]

/-- Two elements of `GradedDual k ℋ` are equal iff all their degree projections agree. -/
theorem ext_proj {f g : GradedDual k ℋ} (h : ∀ n : ℕ, proj k ℋ n f = proj k ℋ n g) : f = g :=
  ext (DirectSum.ext h)

/-- Every element `f : GradedDual k ℋ` equals the finite sum of `lof k ℋ n (proj k ℋ n f)`
over `n ∈ f.toDirectSum.support`. -/
theorem sum_support_lof [∀ (i : ℕ) (φ : Module.Dual k (ℋ i)), Decidable (φ ≠ 0)]
    (f : GradedDual k ℋ) :
    ∑ n ∈ f.toDirectSum.support, lof k ℋ n (proj k ℋ n f) = f := by
  apply ext
  rw [← toDirectSumLinearEquiv_apply, map_sum]
  simp_rw [toDirectSumLinearEquiv_apply, toDirectSum_lof, proj_apply, DirectSum.lof_eq_of]
  exact DFinsupp.sum_single

variable (k ℋ) in
/-- Degree-`n` homogeneous submodule `range (lof k ℋ n)` inside `GradedDual k ℋ`. -/
def pieceSubmodule (n : ℕ) : Submodule k (GradedDual k ℋ) :=
  LinearMap.range (lof k ℋ n)

/-- Unfolding equation for `Bialgebra.GradedDual.pieceSubmodule`. -/
theorem pieceSubmodule_def (n : ℕ) :
    pieceSubmodule k ℋ n = LinearMap.range (lof k ℋ n) := (rfl)

/-- Membership in `pieceSubmodule k ℋ n` holds iff `f` vanishes off degree `n`. -/
@[simp, grind =] theorem mem_pieceSubmodule_iff {n : ℕ} {f : GradedDual k ℋ} :
    f ∈ pieceSubmodule k ℋ n ↔ f = lof k ℋ n (proj k ℋ n f) := by
  refine ⟨?_, fun h ↦ ⟨proj k ℋ n f, h.symm⟩⟩
  rintro ⟨φ, rfl⟩
  rw [proj_lof_same]

/-- Every homogeneous piece `pieceSubmodule k ℋ n` is linearly equivalent to `Dual k (ℋ n)`. -/
def pieceEquiv (n : ℕ) : Module.Dual k (ℋ n) ≃ₗ[k] pieceSubmodule k ℋ n where
  toFun φ := ⟨lof k ℋ n φ, ⟨φ, rfl⟩⟩
  invFun f := proj k ℋ n f.1
  left_inv φ := proj_lof_same n φ
  right_inv f := Subtype.ext ((mem_pieceSubmodule_iff.mp f.2).symm)
  map_add' φ ψ := Subtype.ext (map_add (lof k ℋ n) φ ψ)
  map_smul' r φ := Subtype.ext (map_smul (lof k ℋ n) r φ)

/-- Forward evaluation of `pieceEquiv`. -/
@[simp, grind =] theorem coe_pieceEquiv_apply (n : ℕ) (φ : Module.Dual k (ℋ n)) :
    (pieceEquiv (k := k) (ℋ := ℋ) n φ : GradedDual k ℋ) = lof k ℋ n φ := (rfl)

/-- Inverse evaluation of `pieceEquiv`. -/
@[simp, grind =] theorem pieceEquiv_symm_apply (n : ℕ) (f : pieceSubmodule k ℋ n) :
    (pieceEquiv (k := k) (ℋ := ℋ) n).symm f = proj k ℋ n f.1 := (rfl)

/-- `GradedDual.pieceSubmodule k ℋ` yields an internal direct-sum decomposition of `GradedDual`. -/
theorem isInternal_pieceSubmodule : DirectSum.IsInternal (pieceSubmodule k ℋ) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hsum (z : ⨁ n : ℕ, pieceSubmodule k ℋ n) (m : ℕ) :
        proj k ℋ m (DirectSum.coeAddMonoidHom (pieceSubmodule k ℋ) z) = proj k ℋ m (z m).1 := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i v =>
        simp only [DirectSum.coeAddMonoidHom_of]
        by_cases him : i = m
        · subst him; simp
        · rw [DirectSum.of_eq_of_ne (β := fun n ↦ ↥(pieceSubmodule k ℋ n)) i m v (Ne.symm him),
            ZeroMemClass.coe_zero, map_zero]
          obtain ⟨φ, hφ⟩ := v.2
          rw [← hφ, proj_lof_of_ne him]
      | add _ _ hz₁ hz₂ =>
        rw [map_add, map_add, hz₁, hz₂, DirectSum.add_apply, AddSubmonoid.coe_add, map_add]
    refine DirectSum.ext fun m ↦ Subtype.ext ?_
    have hm := congrArg (proj k ℋ m) hxy
    rw [hsum x m, hsum y m] at hm
    have hx := mem_pieceSubmodule_iff.mp (x m).2
    have hy := mem_pieceSubmodule_iff.mp (y m).2
    rw [hx, hy, hm]
  · intro f
    classical
    refine ⟨∑ n ∈ f.toDirectSum.support,
      DirectSum.of (fun m ↦ ↥(pieceSubmodule k ℋ m)) n ⟨lof k ℋ n (proj k ℋ n f), ⟨_, rfl⟩⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← sum_support_lof f]
    exact Finset.sum_congr rfl fun n _ ↦ DirectSum.coeAddMonoidHom_of _ _ _

/-- `pieceSubmodule k ℋ` is module-finite when `ℋ` is locally finite. -/
instance instIsLocallyFiniteGraded [IsLocallyFiniteGraded k ℋ]
    [∀ n : ℕ, Module.Projective k (ℋ n)] :
    IsLocallyFiniteGraded k (pieceSubmodule k ℋ) where
  finite_piece n := by
    have _ : Module.Finite k (ℋ n) := IsLocallyFiniteGraded.finite_piece n
    exact Module.Finite.equiv (pieceEquiv (k := k) (ℋ := ℋ) n)

/-- Each homogeneous piece of `GradedDual k ℋ` is projective when `ℋ n` is finite projective. -/
instance instProjectivePiece [IsLocallyFiniteGraded k ℋ]
    [∀ n : ℕ, Module.Projective k (ℋ n)] (n : ℕ) :
    Module.Projective k (pieceSubmodule k ℋ n) := by
  have _ : Module.Finite k (ℋ n) := IsLocallyFiniteGraded.finite_piece n
  exact Module.Projective.of_equiv (pieceEquiv (k := k) (ℋ := ℋ) n)

end ModuleAPI

section AddCommGroup

variable {k : Type u} {H : Type v} [CommRing k] [AddCommGroup H] [Module k H]
variable {ℋ : ℕ → Submodule k H}

/-- Additive commutative group structure on `Bialgebra.GradedDual k ℋ` over a commutative ring. -/
instance instAddCommGroup : AddCommGroup (GradedDual k ℋ) where
  __ := instAddCommMonoid
  neg f := ofDirectSum (-f.toDirectSum)
  sub f g := ofDirectSum (f.toDirectSum - g.toDirectSum)
  zsmul z f := ofDirectSum (z • f.toDirectSum)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)

/-- Negation in `GradedDual k ℋ` unwraps to negation. -/
@[simp, grind =] theorem toDirectSum_neg (f : GradedDual k ℋ) :
    (-f).toDirectSum = -f.toDirectSum := (rfl)

end AddCommGroup

section Pairing

variable {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Algebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ]

variable (k ℋ) in
/-- Canonical `k`-bilinear evaluation pairing `GradedDual k ℋ →ₗ[k] H →ₗ[k] k`. -/
def pairing : GradedDual k ℋ →ₗ[k] H →ₗ[k] k :=
  (DirectSum.toModule k ℕ (H →ₗ[k] k) fun n ↦ (gradedProj ℋ n).dualMap) ∘ₗ
    (toDirectSumLinearEquiv k ℋ).toLinearMap

/-- Unfolding equation for `Bialgebra.GradedDual.pairing`. -/
theorem pairing_def :
    pairing k ℋ =
      (DirectSum.toModule k ℕ (H →ₗ[k] k) fun n ↦ (gradedProj ℋ n).dualMap) ∘ₗ
        (toDirectSumLinearEquiv k ℋ).toLinearMap := (rfl)

/-- Evaluation of `pairing` on a homogeneous functional `lof k ℋ n φ`. -/
@[simp, grind =] theorem pairing_lof_apply (n : ℕ) (φ : Module.Dual k (ℋ n)) (x : H) :
    pairing k ℋ (lof k ℋ n φ) x = φ (DirectSum.decompose ℋ x n) := by
  change (DirectSum.toModule k ℕ (H →ₗ[k] k) fun m ↦ (gradedProj ℋ m).dualMap)
    (DirectSum.lof k ℕ _ n φ) x = _
  rw [DirectSum.toModule_lof]
  rfl

/-- On a homogeneous element `x ∈ ℋ n`, `pairing k ℋ (lof k ℋ n φ) x` equals `φ ⟨x, hx⟩`. -/
theorem pairing_lof_mem (n : ℕ) (φ : Module.Dual k (ℋ n)) {x : H} (hx : x ∈ ℋ n) :
    pairing k ℋ (lof k ℋ n φ) x = φ ⟨x, hx⟩ := by
  rw [pairing_lof_apply, ← gradedProj_apply, gradedProj_self ℋ hx]

/-- On a homogeneous element `x ∈ ℋ m` of degree `m ≠ n`, `pairing k ℋ (lof k ℋ n φ) x = 0`. -/
theorem pairing_lof_mem_ne {m n : ℕ} (h : m ≠ n) (φ : Module.Dual k (ℋ n)) {x : H}
    (hx : x ∈ ℋ m) : pairing k ℋ (lof k ℋ n φ) x = 0 := by
  rw [pairing_lof_apply, ← gradedProj_apply, gradedProj_of_mem_ne ℋ h hx, map_zero]

/-- On a homogeneous element `x ∈ ℋ n`, `pairing k ℋ f x` equals `proj k ℋ n f ⟨x, hx⟩`. -/
theorem pairing_mem (f : GradedDual k ℋ) {n : ℕ} {x : H} (hx : x ∈ ℋ n) :
    pairing k ℋ f x = proj k ℋ n f ⟨x, hx⟩ := by
  induction f using induction_on with
  | hzero => simp
  | hlof m φ =>
    by_cases hmn : m = n
    · subst hmn; rw [proj_lof_same, pairing_lof_mem]
    · rw [proj_lof_of_ne hmn, LinearMap.zero_apply, pairing_lof_mem_ne (Ne.symm hmn) φ hx]
  | hadd f₁ f₂ h₁ h₂ => simp [h₁, h₂]

/-- The canonical evaluation pairing embeds `GradedDual k ℋ` injectively into `H →ₗ[k] k`. -/
theorem pairing_injective : Function.Injective (pairing k ℋ) := fun _ _ h ↦ by
  apply ext_proj; intro n; ext x
  have hx := DFunLike.congr_fun h (x : H)
  simpa only [pairing_mem _ x.2] using hx

/-- Two elements of `GradedDual k ℋ` are equal iff they agree on every element of `H`. -/
theorem ext_pairing {f g : GradedDual k ℋ}
    (h : ∀ x : H, pairing k ℋ f x = pairing k ℋ g x) : f = g :=
  pairing_injective (LinearMap.ext h)

/-- An element of `H` annihilated by all graded duals is `0` when all pieces are projective. -/
theorem eq_zero_of_forall_pairing_eq_zero [∀ n : ℕ, Module.Projective k (ℋ n)] {x : H}
    (hx : ∀ f : GradedDual k ℋ, pairing k ℋ f x = 0) : x = 0 := by
  apply (DirectSum.decomposeAlgEquiv ℋ).injective
  apply DirectSum.ext; intro n
  rw [DirectSum.decomposeAlgEquiv_apply, map_zero, DirectSum.zero_apply,
    ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  simpa only [pairing_lof_apply] using hx (lof k ℋ n φ)

end Pairing

end GradedDual

end Carrier

/-! ### 3. Graded dual convolution embedding and algebra structure -/

namespace GradedDual

section ConvolutionEmbedding

variable {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ]

variable (k ℋ) in
/-- Canonical `k`-linear embedding of `GradedDual k ℋ` into `TauCeti.ConvolutionDual k H`. -/
def toConvDual : GradedDual k ℋ →ₗ[k] TauCeti.ConvolutionDual k H :=
  (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap ∘ₗ pairing k ℋ

/-- Unfolding equation for `Bialgebra.GradedDual.toConvDual`. -/
theorem toConvDual_def :
    toConvDual k ℋ =
      (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap ∘ₗ pairing k ℋ := (rfl)

/-- Applying `toConvDual` to `f` evaluates at `x` as `pairing k ℋ f x`. -/
@[simp, grind =] theorem ofConv_toConvDual_apply (f : GradedDual k ℋ) (x : H) :
    (toConvDual k ℋ f).ofConv x = pairing k ℋ f x := (rfl)

/-- `toConvDual` is injective. -/
theorem toConvDual_injective : Function.Injective (toConvDual k ℋ) :=
  (WithConv.linearEquiv k (Module.Dual k H)).symm.injective.comp pairing_injective

private noncomputable def mulPiece (i j : ℕ) (φ : Module.Dual k (ℋ i))
    (ψ : Module.Dual k (ℋ j)) : Module.Dual k (ℋ (i + j)) :=
  TensorProduct.dualDistrib k H H
    ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ) ∘ₗ
      Coalgebra.comul (R := k) ∘ₗ (ℋ (i + j)).subtype

private lemma mulPiece_add_left (i j : ℕ) (φ₁ φ₂ : Module.Dual k (ℋ i))
    (ψ : Module.Dual k (ℋ j)) :
    mulPiece i j (φ₁ + φ₂) ψ = mulPiece i j φ₁ ψ + mulPiece i j φ₂ ψ := by
  ext x; simp [mulPiece, _root_.TensorProduct.add_tmul]

private lemma mulPiece_smul_left (i j : ℕ) (r : k) (φ : Module.Dual k (ℋ i))
    (ψ : Module.Dual k (ℋ j)) :
    mulPiece i j (r • φ) ψ = r • mulPiece i j φ ψ := by
  ext x
  change TensorProduct.dualDistrib k H H
      ((gradedProj ℋ i).dualMap (r • φ) ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ)
      (Coalgebra.comul (R := k) (x : H)) = _
  rw [map_smul, _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rfl

private lemma mulPiece_add_right (i j : ℕ) (φ : Module.Dual k (ℋ i))
    (ψ₁ ψ₂ : Module.Dual k (ℋ j)) :
    mulPiece i j φ (ψ₁ + ψ₂) = mulPiece i j φ ψ₁ + mulPiece i j φ ψ₂ := by
  ext x; simp [mulPiece, _root_.TensorProduct.tmul_add]

private lemma mulPiece_smul_right (i j : ℕ) (r : k) (φ : Module.Dual k (ℋ i))
    (ψ : Module.Dual k (ℋ j)) :
    mulPiece i j φ (r • ψ) = r • mulPiece i j φ ψ := by
  ext x
  change TensorProduct.dualDistrib k H H
      ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap (r • ψ))
      (Coalgebra.comul (R := k) (x : H)) = _
  rw [map_smul, _root_.TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- Bilinear convolution multiplication map on `Bialgebra.GradedDual k ℋ`. -/
noncomputable def gradedMulLinear :
    GradedDual k ℋ →ₗ[k] GradedDual k ℋ →ₗ[k] GradedDual k ℋ :=
  (DirectSum.toModule k ℕ (GradedDual k ℋ →ₗ[k] GradedDual k ℋ) fun i ↦
    { toFun := fun φ ↦
        (DirectSum.toModule k ℕ (GradedDual k ℋ) fun j ↦
          { toFun := fun ψ ↦ lof k ℋ (i + j) (mulPiece i j φ ψ)
            map_add' := fun ψ₁ ψ₂ ↦ by rw [mulPiece_add_right, map_add]
            map_smul' := fun r ψ ↦ by rw [mulPiece_smul_right, map_smul, RingHom.id_apply] }) ∘ₗ
          (toDirectSumLinearEquiv k ℋ).toLinearMap
      map_add' := fun _ _ ↦ linearMap_ext fun j ψ ↦ by simp [mulPiece_add_left]
      map_smul' := fun _ _ ↦ linearMap_ext fun j ψ ↦ by simp [mulPiece_smul_left] }) ∘ₗ
    (toDirectSumLinearEquiv k ℋ).toLinearMap

/-- Convolution multiplication on `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instMul : Mul (GradedDual k ℋ) := ⟨fun f g ↦ gradedMulLinear f g⟩

/-- Multiplicative unit $\varepsilon_H$ in degree `0` of `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instOne : One (GradedDual k ℋ) :=
  ⟨lof k ℋ 0 (Coalgebra.counit.comp (ℋ 0).subtype)⟩

private lemma mul_def_apply (f g : GradedDual k ℋ) : f * g = gradedMulLinear f g := rfl

private lemma mul_lof (i j : ℕ) (φ : Module.Dual k (ℋ i)) (ψ : Module.Dual k (ℋ j)) :
    lof k ℋ i φ * lof k ℋ j ψ = lof k ℋ (i + j) (mulPiece i j φ ψ) := by
  rw [mul_def_apply]
  simp [gradedMulLinear, lof_def]

/-- Degree-`i` product of `lof i φ` and `lof j ψ` in `GradedDual k ℋ`. -/
@[simp, grind =] theorem lof_mul_lof (i j : ℕ) (φ : Module.Dual k (ℋ i))
    (ψ : Module.Dual k (ℋ j)) :
    lof k ℋ i φ * lof k ℋ j ψ =
      lof k ℋ (i + j)
        (TensorProduct.dualDistrib k H H
          ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ) ∘ₗ
            Coalgebra.comul (R := k) ∘ₗ (ℋ (i + j)).subtype) :=
  mul_lof i j φ ψ

section GradedAlgebraOps

variable [Bialgebra.IsGraded k ℋ]

private lemma comul_mem_pair_vanish {n i j : ℕ} (hneq : n ≠ i + j)
    (φ : Module.Dual k (ℋ i)) (ψ : Module.Dual k (ℋ j)) {x : H} (hx : x ∈ ℋ n) :
    TensorProduct.dualDistrib k H H
        ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ)
        (Coalgebra.comul (R := k) x) = 0 := by
  let L : H ⊗[k] H →ₗ[k] k :=
    TensorProduct.dualDistrib k H H ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ)
  have hmem : Coalgebra.comul (R := k) x ∈ ∑ pq ∈ Finset.antidiagonal n,
      LinearMap.range (_root_.TensorProduct.map (ℋ pq.1).subtype (ℋ pq.2).subtype) :=
    Bialgebra.IsGraded.comul_mem_antidiagonal (ℬ := ℋ) hx
  have hle : ∀ pq ∈ Finset.antidiagonal n,
      LinearMap.range (_root_.TensorProduct.map (ℋ pq.1).subtype (ℋ pq.2).subtype) ≤
        LinearMap.ker L := by
    intro pq hpq
    rw [Finset.mem_antidiagonal] at hpq
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      simp only [L, _root_.TensorProduct.map_tmul, Submodule.subtype_apply,
        TensorProduct.dualDistrib_apply, LinearMap.dualMap_apply]
      by_cases hpi : pq.1 = i
      · have hqj : pq.2 ≠ j := fun h ↦ hneq (by omega)
        rw [gradedProj_of_mem_ne ℋ hqj v.2, map_zero, mul_zero]
      · rw [gradedProj_of_mem_ne ℋ hpi u.2, map_zero, zero_mul]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have hker : ∀ s : Finset (ℕ × ℕ),
      (∀ pq ∈ s, LinearMap.range (_root_.TensorProduct.map (ℋ pq.1).subtype (ℋ pq.2).subtype) ≤
        LinearMap.ker L) →
      ∑ pq ∈ s, LinearMap.range (_root_.TensorProduct.map (ℋ pq.1).subtype (ℋ pq.2).subtype) ≤
        LinearMap.ker L := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Submodule.add_eq_sup]
      exact sup_le (hs a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  exact hker (Finset.antidiagonal n) hle hmem

/-- `toConvDual` preserves the multiplicative identity `1`. -/
@[simp, grind =] theorem toConvDual_one : toConvDual k ℋ 1 = 1 := by
  classical
  ext x
  rw [ofConv_toConvDual_apply]
  change pairing k ℋ (lof k ℋ 0 (Coalgebra.counit.comp (ℋ 0).subtype)) x =
    Coalgebra.counit (R := k) x
  rw [← DirectSum.sum_support_decompose ℋ x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0
  · subst hn; rw [pairing_lof_mem 0 _ (DirectSum.decompose ℋ x 0).2]; rfl
  · rw [pairing_lof_mem_ne hn _ (DirectSum.decompose ℋ x n).2,
      Bialgebra.IsGraded.counit_eq_zero_of_ne_zero (ℬ := ℋ) hn (DirectSum.decompose ℋ x n).2]

/-- `toConvDual` preserves multiplication, sending `f * g` to convolution product. -/
@[simp, grind =] theorem toConvDual_mul (f g : GradedDual k ℋ) :
    toConvDual k ℋ (f * g) = toConvDual k ℋ f * toConvDual k ℋ g := by
  classical
  induction f using induction_on with
  | hzero =>
    rw [mul_def_apply, map_zero, LinearMap.zero_apply, map_zero, zero_mul]
  | hlof i φ =>
    induction g using induction_on with
    | hzero =>
      rw [mul_def_apply, map_zero, map_zero, mul_zero]
    | hlof j ψ =>
      rw [mul_lof]
      ext x
      rw [ofConv_toConvDual_apply]
      have hconv : (toConvDual k ℋ (lof k ℋ i φ) * toConvDual k ℋ (lof k ℋ j ψ)) x =
          TensorProduct.dualDistrib k H H
            ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ)
            (Coalgebra.comul (R := k) x) := by
        let f' : WithConv (H →ₗ[k] k) := toConvDual k ℋ (lof k ℋ i φ)
        let g' : WithConv (H →ₗ[k] k) := toConvDual k ℋ (lof k ℋ j ψ)
        change (f' * g') x = _
        rw [(ℛ k x).convMul_apply f' g', ← (ℛ k x).eq, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change (toConvDual k ℋ (lof k ℋ i φ)).ofConv ((ℛ k x).left r) *
            (toConvDual k ℋ (lof k ℋ j ψ)).ofConv ((ℛ k x).right r) = _
        simp only [ofConv_toConvDual_apply, pairing_lof_apply,
          TensorProduct.dualDistrib_apply, LinearMap.dualMap_apply, gradedProj_apply]
      change pairing k ℋ (lof k ℋ (i + j) (mulPiece i j φ ψ)) x =
        (toConvDual k ℋ (lof k ℋ i φ) * toConvDual k ℋ (lof k ℋ j ψ)) x
      rw [hconv]
      have hdecomp : x = ∑ n ∈ (DirectSum.decompose ℋ x).support,
          (DirectSum.decompose ℋ x n : H) := (DirectSum.sum_support_decompose ℋ x).symm
      have hL : pairing k ℋ (lof k ℋ (i + j) (mulPiece i j φ ψ))
            (∑ n ∈ (DirectSum.decompose ℋ x).support, (DirectSum.decompose ℋ x n : H)) =
          ∑ n ∈ (DirectSum.decompose ℋ x).support,
            TensorProduct.dualDistrib k H H
              ((gradedProj ℋ i).dualMap φ ⊗ₜ[k] (gradedProj ℋ j).dualMap ψ)
              (Coalgebra.comul (R := k) (DirectSum.decompose ℋ x n : H)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n = i + j
        · subst hn
          rw [pairing_lof_mem _ _ (DirectSum.decompose ℋ x (i + j)).2]
          rfl
        · rw [pairing_lof_mem_ne hn _ (DirectSum.decompose ℋ x n).2,
            comul_mem_pair_vanish hn φ ψ (DirectSum.decompose ℋ x n).2]
      conv_lhs => rw [hdecomp]
      conv_rhs => rw [hdecomp]
      rw [hL, map_sum, map_sum]
    | hadd g₁ g₂ hg₁ hg₂ =>
      rw [mul_def_apply, map_add, ← mul_def_apply, ← mul_def_apply, map_add, map_add, hg₁, hg₂,
        mul_add]
  | hadd f₁ f₂ hf₁ hf₂ =>
    rw [mul_def_apply, LinearMap.map_add, LinearMap.add_apply, ← mul_def_apply, ← mul_def_apply,
      map_add, map_add, hf₁, hf₂, add_mul]

/-- Associative unital semiring structure on `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instSemiring : Semiring (GradedDual k ℋ) where
  __ := instAddCommMonoid
  one := 1
  mul := (· * ·)
  left_distrib _ _ _ := toConvDual_injective (by simp [mul_add])
  right_distrib _ _ _ := toConvDual_injective (by simp [add_mul])
  zero_mul _ := toConvDual_injective (by simp)
  mul_zero _ := toConvDual_injective (by simp)
  mul_assoc _ _ _ := toConvDual_injective (by simp [mul_assoc])
  one_mul _ := toConvDual_injective (by simp)
  mul_one _ := toConvDual_injective (by simp)

/-- Unital `k`-algebra structure on `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instAlgebra : Algebra k (GradedDual k ℋ) :=
  Algebra.ofModule
    (fun _ _ _ ↦ toConvDual_injective (by simp [Algebra.smul_mul_assoc]))
    (fun _ _ _ ↦ toConvDual_injective (by simp [Algebra.mul_smul_comm]))

/-- Evaluation of `algebraMap k (GradedDual k ℋ)` via `toConvDual`. -/
@[simp, grind =] theorem toConvDual_algebraMap (r : k) :
    toConvDual k ℋ (algebraMap k (GradedDual k ℋ) r) =
      algebraMap k (TauCeti.ConvolutionDual k H) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toConvDual_one, ← Algebra.algebraMap_eq_smul_one]

/-- Multiplicative pairing formula `pairing (f * g) x = (toConvDual f * toConvDual g) x`. -/
theorem pairing_mul (f g : GradedDual k ℋ) (x : H) :
    pairing k ℋ (f * g) x =
      (toConvDual k ℋ f * toConvDual k ℋ g).ofConv x := by
  rw [← ofConv_toConvDual_apply, toConvDual_mul]

/-- Multiplicative pairing formula evaluated along a coproduct representation `r` of `x`. -/
theorem pairing_mul_eq_sum {ι : Type*} (f g : GradedDual k ℋ) {x : H}
    (r : Coalgebra.Repr k x ι) :
    pairing k ℋ (f * g) x =
      ∑ i ∈ r.index, pairing k ℋ f (r.left i) * pairing k ℋ g (r.right i) := by
  rw [pairing_mul]
  let f' : WithConv (H →ₗ[k] k) := toConvDual k ℋ f
  let g' : WithConv (H →ₗ[k] k) := toConvDual k ℋ g
  exact r.convMul_apply f' g'

/-- Evaluation of `pairing` at `1 : GradedDual k ℋ` recovers `Coalgebra.counit`. -/
@[simp, grind =] theorem pairing_one (x : H) :
    pairing k ℋ 1 x = Coalgebra.counit (R := k) x := by
  rw [← ofConv_toConvDual_apply, toConvDual_one]
  rfl

/-- `GradedDual.pieceSubmodule k ℋ` forms a graded monoid in `GradedDual k ℋ`. -/
instance instGradedMonoid : SetLike.GradedMonoid (pieceSubmodule k ℋ) where
  one_mem := ⟨_, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    rw [lof_mul_lof]
    exact ⟨_, rfl⟩

/-- `GradedDual k ℋ` is internally `ℕ`-graded by `GradedDual.pieceSubmodule k ℋ`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (pieceSubmodule k ℋ) :=
  DirectSum.IsInternal.gradedAlgebra isInternal_pieceSubmodule

/-- When `H` is cocommutative, `GradedDual k ℋ` is a commutative semiring. -/
@[instance_reducible] noncomputable def commSemiringOfIsCocomm [Coalgebra.IsCocomm k H] :
    CommSemiring (GradedDual k ℋ) where
  __ := instSemiring
  mul_comm _ _ := toConvDual_injective (by rw [toConvDual_mul, toConvDual_mul, mul_comm])

end GradedAlgebraOps

end ConvolutionEmbedding

section RingStructure

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Bialgebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] [Bialgebra.IsGraded k ℋ]

/-- Associative unital ring structure on `Bialgebra.GradedDual k ℋ` over a commutative ring. -/
noncomputable instance instRing : Ring (GradedDual k ℋ) :=
  { instAddCommGroup, instSemiring with }

/-- When `H` is cocommutative over a commutative ring `k`, `GradedDual k ℋ` is a commutative
ring. -/
@[instance_reducible] noncomputable def commRingOfIsCocomm [Coalgebra.IsCocomm k H] :
    CommRing (GradedDual k ℋ) where
  __ := instRing
  mul_comm _ _ := toConvDual_injective (by rw [toConvDual_mul, toConvDual_mul, mul_comm])

end RingStructure

end GradedDual

end Bialgebra
