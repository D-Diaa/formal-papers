module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.FinitePresentation

import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Colimit.Isomorphism
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Compactness of Finitely Presented Modules and Algebras Against Directed Colimits

This module establishes the compactness properties characterizing finitely generated and finitely
presented modules and algebras against directed colimits:

* Over any semiring `R`, two `R`-linear maps from a finitely generated left `R`-module `M` into
  stages of `(G i, f i j)` become equal in `DirectLimit G f` (and in `Module.DirectLimit G f`) if
  and only if they become equal at some common later stage.
* Over any ring `R`, every `R`-linear map from a finitely presented left `R`-module `M` into
  `DirectLimit G f` (and into `Module.DirectLimit G f`) factors through some stage `G i`, inducing
  the canonical additive isomorphism `PaperLib.DirectLimit.Module.homAddEquiv` and, over a
  commutative ring `R`, the `R`-linear isomorphism `PaperLib.DirectLimit.Module.homLinearEquiv`.
* Over a commutative semiring `A`, two `A`-algebra maps from an `A`-algebra `S` of finite type into
  stages `B i` and `B j` become equal in `DirectLimit B f` if and only if they agree at some common
  later stage, and surjectivity of `lTensor (DirectLimit B f) φ` (for `T` of finite type) descends
  and persists to all stages `k ≥ i` from some stage `i` onward.
* Over a commutative ring `A`, bijectivity of `lTensor (DirectLimit B f) φ` promotes at some stage
  to an algebra equivalence, and any colimit base-change algebra equivalence between finitely
  presented commutative `A`-algebras spreads out to a finite stage.
* A sharpness counterexample on `ℕ →₀ ℤ` shows finite generation is indispensable in stage
  factorization.

## Main declarations

* `PaperLib.DirectLimit.Module.exists_comp_eq_comp_of_finite`,
  `PaperLib.DirectLimit.Module.comp_eq_comp_iff_of_finite`,
  `PaperLib.DirectLimit.Module.comp_eq_comp_iff_of_finite'`,
  `PaperLib.Module.DirectLimit.exists_comp_eq_comp_of_finite`,
  `PaperLib.Module.DirectLimit.comp_eq_comp_iff_of_finite`,
  `PaperLib.Module.DirectLimit.comp_eq_comp_iff_of_finite'`
* `PaperLib.DirectLimit.Module.exists_eq_comp_of_finitePresentation`,
  `PaperLib.Module.DirectLimit.exists_eq_comp_of_finitePresentation`
* `PaperLib.DirectLimit.Module.homAddEquiv`, `PaperLib.DirectLimit.Module.homLinearEquiv`
* `PaperLib.DirectLimit.Algebra.comp_eq_comp_iff_of_finiteType`
* `PaperLib.AlgHom.exists_forall_ge_surjective_lTensor_of_finiteType`,
  `PaperLib.AlgHom.exists_surjective_lTensor_of_finiteType`,
  `PaperLib.AlgHom.exists_algEquiv_lTensor_of_finitePresentation`
* `PaperLib.DirectLimit.Algebra.exists_algEquiv_baseChange_of_finitePresentation`
* `PaperLib.DirectLimit.Module.directLimitFinLinearEquivFinsupp`,
  `PaperLib.DirectLimit.Module.not_exists_eq_comp_of_finsupp`

## References

* Jiří Adámek and Jiří Rosický, *Locally Presentable and Accessible Categories*, Cambridge
  University Press, 1994, DOI `10.1017/cbo9780511600579`.
* Bo Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften, Springer,
  1975, DOI `10.1007/978-3-642-66066-5`.
* David Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics, Springer, 1995,
  DOI `10.1007/978-1-4612-5350-1`.
-/

public section

open scoped TensorProduct

namespace PaperLib

namespace DirectLimit.Module

open _root_.DirectLimit.Module

section Finite

variable {R ι : Type*} [Semiring R] [Preorder ι] {G : ι → Type*}
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  {M : Type*} [AddCommMonoid M] [Module R M]

private theorem of_comp_f {i j : ι} (hij : i ≤ j) :
    of R ι G f j ∘ₗ f i j hij = of R ι G f i :=
  LinearMap.ext fun _ ↦ of_f

/-- Two `R`-linear maps from a finitely generated left `R`-module into a stage `j` of a directed
colimit of `R`-modules that agree in the colimit already agree at some later stage `k ≥ j`. -/
theorem exists_comp_eq_comp_of_finite [Module.Finite R M] {j : ι}
    {ψ₁ ψ₂ : M →ₗ[R] G j} (h : of R ι G f j ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂) :
    ∃ k, ∃ hjk : j ≤ k, f j k hjk ∘ₗ ψ₁ = f j k hjk ∘ₗ ψ₂ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hgen (x : s) : ∃ k, ∃ hjk : j ≤ k, f j k hjk (ψ₁ x.1) = f j k hjk (ψ₂ x.1) := by
    have hx := DFunLike.congr_fun h x.1
    simp only [LinearMap.coe_comp, Function.comp_apply, of_apply] at hx
    obtain ⟨k, hk₁, _, hk⟩ := Quotient.eq.mp hx
    exact ⟨k, hk₁, hk⟩
  choose k hjk hk using hgen
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le k
  obtain ⟨l, hjl, hl₀l⟩ := exists_ge_ge j l₀
  have hkl (x : s) : k x ≤ l := (hl₀ x).trans hl₀l
  have hle : (⊤ : Submodule R M) ≤ (f j l hjl ∘ₗ ψ₁).eqLocus (f j l hjl ∘ₗ ψ₂) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    simp only [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply]
    rw [← DirectedSystem.map_map' f (hjk ⟨x, hx⟩) (hkl ⟨x, hx⟩), hk ⟨x, hx⟩]
    exact DirectedSystem.map_map' f _ _ _
  exact ⟨l, hjl, LinearMap.ext fun _ ↦ hle Submodule.mem_top⟩

/-- Two `R`-linear maps from a finitely generated left `R`-module into the same stage `j` of a
directed colimit of `R`-modules become equal in the colimit if and only if they become equal at
some stage `k ≥ j`. -/
theorem comp_eq_comp_iff_of_finite [Module.Finite R M] {j : ι} {ψ₁ ψ₂ : M →ₗ[R] G j} :
    of R ι G f j ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂ ↔
      ∃ k, ∃ hjk : j ≤ k, f j k hjk ∘ₗ ψ₁ = f j k hjk ∘ₗ ψ₂ := by
  refine ⟨exists_comp_eq_comp_of_finite, ?_⟩
  rintro ⟨k, hjk, hk⟩
  rw [← of_comp_f hjk, LinearMap.comp_assoc, hk, ← LinearMap.comp_assoc]

/-- Two `R`-linear maps from a finitely generated left `R`-module into stages `i` and `j` of a
directed colimit of `R`-modules become equal in the colimit if and only if they become equal at
some common later stage `k`. -/
theorem comp_eq_comp_iff_of_finite' [Module.Finite R M] {i j : ι}
    {ψ₁ : M →ₗ[R] G i} {ψ₂ : M →ₗ[R] G j} :
    of R ι G f i ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂ ↔
      ∃ k, ∃ (hik : i ≤ k) (hjk : j ≤ k), f i k hik ∘ₗ ψ₁ = f j k hjk ∘ₗ ψ₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
    have hm : of R ι G f m ∘ₗ (f i m him ∘ₗ ψ₁) = of R ι G f m ∘ₗ (f j m hjm ∘ₗ ψ₂) := by
      simpa only [← LinearMap.comp_assoc, of_comp_f] using h
    obtain ⟨k, hmk, hk⟩ := exists_comp_eq_comp_of_finite hm
    refine ⟨k, him.trans hmk, hjm.trans hmk, LinearMap.ext fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hk x
    simpa only [LinearMap.coe_comp, Function.comp_apply, DirectedSystem.map_map' f] using hx
  · rintro ⟨k, hik, hjk, hk⟩
    rw [← of_comp_f hik, ← of_comp_f hjk, LinearMap.comp_assoc, hk, ← LinearMap.comp_assoc]

end Finite

section FinitePresentation

variable {R ι : Type*} [Ring R] [Preorder ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Every `R`-linear map from a finitely presented left `R`-module into a directed colimit of
`R`-modules factors through some stage `G i`. -/
theorem exists_eq_comp_of_finitePresentation [Module.FinitePresentation R M]
    (φ : M →ₗ[R] DirectLimit G f) :
    ∃ i, ∃ ψ : M →ₗ[R] G i, φ = of R ι G f i ∘ₗ ψ := by
  classical
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R M
  let φ₀ : (Fin n → R) →ₗ[R] DirectLimit G f := φ ∘ₗ e.symm.toLinearMap ∘ₗ K.mkQ
  choose j x hx using fun a : Fin n ↦ _root_.DirectLimit.exists_eq_mk f (φ₀ (Pi.single a 1))
  obtain ⟨i₀, hji₀⟩ := Finite.exists_le j
  let ψ₀ : (Fin n → R) →ₗ[R] G i₀ :=
    Fintype.linearCombination R fun a ↦ f (j a) i₀ (hji₀ a) (x a)
  have hψ₀ : of R ι G f i₀ ∘ₗ ψ₀ = φ₀ := LinearMap.ext fun v ↦ by
    have hv : v = ∑ a : Fin n, v a • Pi.single a (1 : R) := by
      ext b
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [LinearMap.coe_comp, Function.comp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (v a • ·) ?_
    simp only [ψ₀, Fintype.linearCombination_apply_single, one_smul, of_apply,
      _root_.DirectLimit.mk_apply, hx]
  obtain ⟨s, hs⟩ := hK
  have hrel (t : s) : ∃ m, ∃ him : i₀ ≤ m, f i₀ m him (ψ₀ t.1) = 0 := by
    have htK : t.1 ∈ K := hs ▸ Submodule.subset_span t.2
    have hzero : of R ι G f i₀ (ψ₀ t.1) = 0 := by
      have h1 := DFunLike.congr_fun hψ₀ t.1
      simpa only [φ₀, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr htK, map_zero] using h1
    exact (_root_.DirectLimit.exists_eq_zero (f := (f · · ·)) ⟨i₀, ψ₀ t.1⟩).mp hzero
  choose m him hm using hrel
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le m
  obtain ⟨l, hil, hl₀l⟩ := exists_ge_ge i₀ l₀
  have hml (t : s) : m t ≤ l := (hl₀ t).trans hl₀l
  have hker : K ≤ LinearMap.ker (f i₀ l hil ∘ₗ ψ₀) := by
    rw [← hs, Submodule.span_le]
    intro t ht
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
    rw [← DirectedSystem.map_map' f (him ⟨t, ht⟩) (hml ⟨t, ht⟩), hm ⟨t, ht⟩, map_zero]
  let ψbar : ((Fin n → R) ⧸ K) →ₗ[R] G l := K.liftQ (f i₀ l hil ∘ₗ ψ₀) hker
  refine ⟨l, ψbar ∘ₗ e.toLinearMap, ?_⟩
  have hbar : of R ι G f l ∘ₗ ψbar = φ ∘ₗ e.symm.toLinearMap := LinearMap.ext fun q ↦ by
    refine Submodule.Quotient.induction_on K q fun v ↦ ?_
    have hv := DFunLike.congr_fun hψ₀ v
    simpa only [ψbar, φ₀, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, of_f] using hv
  ext x
  have hx' := DFunLike.congr_fun hbar (e x)
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using hx'.symm

end FinitePresentation

section HomEquiv

section Semiring

variable (R ι : Type*) [Semiring R] [Preorder ι] (G : ι → Type*)
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)]
  (M : Type*) [AddCommMonoid M] [Module R M]

/-- Postcomposing `R`-linear maps out of `M` with the transition maps of a directed system `G`
makes `fun i ↦ M →ₗ[R] G i` into a directed system of additive commutative monoids. -/
scoped instance instDirectedSystemHomAddMonoidHom :
    DirectedSystem (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ (LinearMap.compRight ℕ (f i j hij)).toAddMonoidHom) where
  map_self _ ψ := LinearMap.ext fun x ↦ DirectedSystem.map_self' f (ψ x)
  map_map _ _ _ hij hjk ψ := LinearMap.ext fun x ↦ DirectedSystem.map_map' f hij hjk (ψ x)

private noncomputable def homLiftAddMonoidHom [IsDirectedOrder ι] [Nonempty ι] :
    DirectLimit (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ (LinearMap.compRight ℕ (f i j hij)).toAddMonoidHom) →+
      (M →ₗ[R] DirectLimit G f) where
  toFun := _root_.DirectLimit.lift
    (fun i j hij ↦ (LinearMap.compRight ℕ (f i j hij)).toAddMonoidHom)
    (fun i ψ ↦ of R ι G f i ∘ₗ ψ)
    (fun _ _ _ _ ↦ LinearMap.ext fun _ ↦ of_f.symm)
  map_zero' := by
    let i := Classical.arbitrary ι
    rw [_root_.DirectLimit.zero_def i, _root_.DirectLimit.lift_def, LinearMap.comp_zero]
  map_add' := _root_.DirectLimit.induction₂ _ fun _ _ _ ↦ by
    rw [_root_.DirectLimit.add_def, _root_.DirectLimit.lift_def,
      _root_.DirectLimit.lift_def, _root_.DirectLimit.lift_def, LinearMap.comp_add]

end Semiring

section Ring

variable (R ι : Type*) [Ring R] [Preorder ι] (G : ι → Type*)
  [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  (M : Type*) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]

/-- For a finitely presented left `R`-module `M` over any ring `R`, postcomposition with the
canonical colimit maps induces an additive isomorphism
`colim Hom_R(M, G i) ≃+ Hom_R(M, colim G i)`. -/
noncomputable def homAddEquiv :
    DirectLimit (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ (LinearMap.compRight ℕ (f i j hij)).toAddMonoidHom) ≃+
      (M →ₗ[R] DirectLimit G f) :=
  AddEquiv.ofBijective (homLiftAddMonoidHom R ι G f M)
    ⟨_root_.DirectLimit.induction₂ _ fun i _ _ h ↦ by
        obtain ⟨k, hik, hk⟩ := exists_comp_eq_comp_of_finite (j := i) h
        exact Quotient.sound ⟨k, hik, hik, hk⟩,
      fun φ ↦ by
        obtain ⟨i, ψ, rfl⟩ := exists_eq_comp_of_finitePresentation φ
        exact ⟨⟦⟨i, ψ⟩⟧, rfl⟩⟩

/-- Definitional expansion of `PaperLib.DirectLimit.Module.homAddEquiv` via
`DirectLimit.lift`. -/
theorem homAddEquiv_def
    (z : DirectLimit (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ (LinearMap.compRight ℕ (f i j hij)).toAddMonoidHom)) :
    homAddEquiv R ι G f M z =
      _root_.DirectLimit.lift
        (fun i j hij ↦ (LinearMap.compRight ℕ (f i j hij)).toAddMonoidHom)
        (fun i ψ ↦ of R ι G f i ∘ₗ ψ)
        (fun _ _ _ _ ↦ LinearMap.ext fun _ ↦ of_f.symm) z := by
  rfl

/-- Evaluating `PaperLib.DirectLimit.Module.homAddEquiv` on a stage representative `⟦⟨i, ψ⟩⟧`
postcomposes `ψ` with the canonical colimit map `of R ι G f i`. -/
@[simp, grind =]
theorem homAddEquiv_mk (i : ι) (ψ : M →ₗ[R] G i) :
    homAddEquiv R ι G f M ⟦⟨i, ψ⟩⟧ = of R ι G f i ∘ₗ ψ := by
  rfl

/-- Pointwise evaluation of `PaperLib.DirectLimit.Module.homAddEquiv` on `⟦⟨i, ψ⟩⟧` and
`m : M`. -/
@[grind =]
theorem homAddEquiv_apply_mk_apply (i : ι) (ψ : M →ₗ[R] G i) (m : M) :
    homAddEquiv R ι G f M ⟦⟨i, ψ⟩⟧ m = of R ι G f i (ψ m) := by
  rfl

end Ring

section CommSemiring

variable (R ι : Type*) [CommSemiring R] [Preorder ι] (G : ι → Type*)
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)]
  (M : Type*) [AddCommMonoid M] [Module R M]

/-- Over a commutative semiring `R`, postcomposition `LinearMap.llcomp R M (G i) (G j) (f i j hij)`
makes `fun i ↦ M →ₗ[R] G i` into a directed system of `R`-modules. -/
scoped instance instDirectedSystemHomLinearMap :
    DirectedSystem (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij)) where
  map_self _ ψ := LinearMap.ext fun x ↦ DirectedSystem.map_self' f (ψ x)
  map_map _ _ _ hij hjk ψ := LinearMap.ext fun x ↦ DirectedSystem.map_map' f hij hjk (ψ x)

private noncomputable def homLiftLinearMap [IsDirectedOrder ι] [Nonempty ι] :
    DirectLimit (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij)) →ₗ[R]
      (M →ₗ[R] DirectLimit G f) :=
  lift R ι (fun i ↦ M →ₗ[R] G i)
    (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij))
    (fun i ↦ LinearMap.llcomp R M (G i) (DirectLimit G f) (of R ι G f i))
    (fun _ _ _ _ ↦ LinearMap.ext fun _ ↦ of_f)

end CommSemiring

section CommRing

variable (R ι : Type*) [CommRing R] [Preorder ι] (G : ι → Type*)
  [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  (M : Type*) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]

/-- For a finitely presented `R`-module `M` over a commutative ring `R`, postcomposition with the
canonical colimit maps induces an `R`-linear isomorphism
`colim Hom_R(M, G i) ≃ₗ[R] Hom_R(M, colim G i)`. -/
noncomputable def homLinearEquiv :
    DirectLimit (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij)) ≃ₗ[R]
      (M →ₗ[R] DirectLimit G f) :=
  LinearEquiv.ofBijective (homLiftLinearMap R ι G f M)
    ⟨_root_.DirectLimit.induction₂ _ fun i _ _ h ↦ by
        obtain ⟨k, hik, hk⟩ := exists_comp_eq_comp_of_finite (j := i) h
        exact Quotient.sound ⟨k, hik, hik, hk⟩,
      fun φ ↦ by
        obtain ⟨i, ψ, rfl⟩ := exists_eq_comp_of_finitePresentation φ
        exact ⟨⟦⟨i, ψ⟩⟧, rfl⟩⟩

/-- Definitional expansion of `PaperLib.DirectLimit.Module.homLinearEquiv` via
`DirectLimit.Module.lift`. -/
theorem homLinearEquiv_def
    (z : DirectLimit (fun i ↦ M →ₗ[R] G i)
      (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij))) :
    homLinearEquiv R ι G f M z =
      lift R ι (fun i ↦ M →ₗ[R] G i)
        (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij))
        (fun i ↦ LinearMap.llcomp R M (G i) (DirectLimit G f) (of R ι G f i))
        (fun _ _ _ _ ↦ LinearMap.ext fun _ ↦ of_f) z := by
  rfl

/-- Evaluating `PaperLib.DirectLimit.Module.homLinearEquiv` on a stage representative `⟦⟨i, ψ⟩⟧`
postcomposes `ψ` with the canonical colimit map `of R ι G f i`. -/
@[simp, grind =]
theorem homLinearEquiv_mk (i : ι) (ψ : M →ₗ[R] G i) :
    homLinearEquiv R ι G f M ⟦⟨i, ψ⟩⟧ = of R ι G f i ∘ₗ ψ := by
  rfl

/-- Evaluating `PaperLib.DirectLimit.Module.homLinearEquiv` on a canonical stage element
`of ... i ψ` postcomposes `ψ` with `of R ι G f i`. -/
@[grind =]
theorem homLinearEquiv_of (i : ι) (ψ : M →ₗ[R] G i) :
    homLinearEquiv R ι G f M
      (of R ι (fun i ↦ M →ₗ[R] G i)
        (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij)) i ψ) =
      of R ι G f i ∘ₗ ψ := by
  rfl

/-- Pointwise evaluation of `PaperLib.DirectLimit.Module.homLinearEquiv` on `of ... i ψ` and
`m : M`. -/
@[grind =]
theorem homLinearEquiv_apply_of_apply (i : ι) (ψ : M →ₗ[R] G i) (m : M) :
    homLinearEquiv R ι G f M
      (of R ι (fun i ↦ M →ₗ[R] G i)
        (fun i j hij ↦ LinearMap.llcomp R M (G i) (G j) (f i j hij)) i ψ) m =
      of R ι G f i (ψ m) := by
  rfl

end CommRing

end HomEquiv

/-- The constant family of `R`-modules with identity transition maps forms a directed system. -/
scoped instance instDirectedSystemConst {R ι N : Type*} [Semiring R] [Preorder ι] [AddCommMonoid N]
    [Module R N] : DirectedSystem (fun _ : ι ↦ N) (fun _ _ _ ↦ (LinearMap.id : N →ₗ[R] N)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

section Counterexample

/-- The `ℤ`-linear zero-extension transition map `(Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ)` for `k ≤ l`,
placing a `k`-tuple in the first `k` coordinates via `Fin.castLE hkl` and `0` elsewhere. -/
def finZeroExtend (k l : ℕ) (hkl : k ≤ l) : (Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ) :=
  ∑ i : Fin k, (LinearMap.single ℤ (fun _ : Fin l ↦ ℤ) (Fin.castLE hkl i)).comp (LinearMap.proj i)

/-- Definitional expansion of `finZeroExtend` as a sum of coordinate projections and inclusions. -/
theorem finZeroExtend_def (k l : ℕ) (hkl : k ≤ l) :
    finZeroExtend k l hkl =
      ∑ i : Fin k,
        (LinearMap.single ℤ (fun _ : Fin l ↦ ℤ) (Fin.castLE hkl i)).comp (LinearMap.proj i) := by
  rfl

/-- Coordinatewise formula for `finZeroExtend k l hkl v j`: equals `v ⟨j, h⟩` for `j < k` and `0`
otherwise. -/
@[simp, grind =]
theorem finZeroExtend_apply (k l : ℕ) (hkl : k ≤ l) (v : Fin k → ℤ) (j : Fin l) :
    finZeroExtend k l hkl v j = if h : (j : ℕ) < k then v ⟨j, h⟩ else 0 := by
  simp only [finZeroExtend, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.proj_apply, LinearMap.coe_single, Finset.sum_apply, Pi.single_apply]
  by_cases hj : (j : ℕ) < k
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hne
      have hne' : j ≠ Fin.castLE hkl i := fun h ↦ hne (Fin.ext (congrArg Fin.val h).symm)
      simp [hne']
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne' : j ≠ Fin.castLE hkl i := fun h ↦ by
      have hi := i.isLt
      rw [show (i : ℕ) = (j : ℕ) from (congrArg Fin.val h).symm] at hi
      exact hj hi
    simp [hne']

/-- Zero-extension makes `fun k : ℕ ↦ Fin k → ℤ` into a directed system of free `ℤ`-modules of
finite rank. -/
scoped instance instDirectedSystemFinZeroExtend :
    DirectedSystem (fun k ↦ Fin k → ℤ) (finZeroExtend · · ·) where
  map_self _ v := funext fun j ↦ by rw [finZeroExtend_apply, dite_eq_left j.isLt]
  map_map _ l k hkl _ v := funext fun j ↦ by
    simp only [finZeroExtend_apply]
    by_cases hj : (j : ℕ) < l
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj, dite_eq_right (fun hk ↦ hj (lt_of_lt_of_le hk hkl))]

/-- The `ℤ`-linear stage embedding `(Fin k → ℤ) →ₗ[ℤ] (ℕ →₀ ℤ)` placing coordinates in the first `k`
positions. -/
noncomputable def finToFinsupp (k : ℕ) : (Fin k → ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) :=
  ∑ i : Fin k, (Finsupp.lsingle (R := ℤ) (i : ℕ)).comp (LinearMap.proj i)

/-- Definitional expansion of `finToFinsupp` as a sum of coordinate projections into `ℕ →₀ ℤ`. -/
theorem finToFinsupp_def (k : ℕ) :
    finToFinsupp k = ∑ i : Fin k, (Finsupp.lsingle (R := ℤ) (i : ℕ)).comp (LinearMap.proj i) := by
  rfl

/-- Coordinatewise formula for `finToFinsupp k v n`: equals `v ⟨n, h⟩` for `n < k` and `0`
otherwise. -/
@[simp, grind =]
theorem finToFinsupp_apply (k : ℕ) (v : Fin k → ℤ) (n : ℕ) :
    finToFinsupp k v n = if h : n < k then v ⟨n, h⟩ else 0 := by
  have hsum : finToFinsupp k v n = ∑ i : Fin k, (Finsupp.single (i : ℕ) (v i)) n := by
    simp [finToFinsupp]
  rw [hsum]
  by_cases hn : n < k
  · rw [dite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hne
      have hval : (i : ℕ) ≠ n := fun h ↦ hne (Fin.ext h)
      simp [hval]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [dite_eq_right hn]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hval : (i : ℕ) ≠ n := ne_of_lt (lt_of_lt_of_le i.isLt (not_lt.mp hn))
    simp [hval]

private noncomputable def finsuppToDirectLimitFin :
    (ℕ →₀ ℤ) →ₗ[ℤ] DirectLimit (fun k ↦ Fin k → ℤ) finZeroExtend :=
  Finsupp.linearCombination ℤ fun n : ℕ ↦
    of ℤ ℕ (fun k ↦ Fin k → ℤ) finZeroExtend (n + 1) (Pi.single (Fin.last n) 1)

/-- The canonical `ℤ`-linear isomorphism `colim_{k : ℕ} (Fin k → ℤ) ≃ₗ[ℤ] (ℕ →₀ ℤ)` assembling the
coordinate embeddings `finToFinsupp k`. -/
noncomputable def directLimitFinLinearEquivFinsupp :
    DirectLimit (fun k ↦ Fin k → ℤ) finZeroExtend ≃ₗ[ℤ] (ℕ →₀ ℤ) :=
  LinearEquiv.ofLinearMap
    (lift ℤ ℕ (fun k ↦ Fin k → ℤ) finZeroExtend finToFinsupp fun k l hkl _ ↦ by
      ext n
      simp only [finToFinsupp_apply, finZeroExtend_apply]
      by_cases hl : n < l
      · rw [dite_eq_left hl]
      · rw [dite_eq_right hl, dite_eq_right (fun hk ↦ hl (lt_of_lt_of_le hk hkl))])
    finsuppToDirectLimitFin
    (Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun a ↦ Finsupp.ext fun m ↦ by
      simp only [finsuppToDirectLimitFin, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lsingle_apply, LinearMap.id_coe, id_eq]
      rw [Finsupp.linearCombination_single, ← map_smul, lift_of]
      simp only [finToFinsupp_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hmn : m = n
      · subst hmn
        rw [dite_eq_left (Nat.lt_succ_self m), ite_eq_left rfl]
        have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [hlast, Pi.single_eq_same, mul_one]
      · rw [ite_eq_right (Ne.symm hmn)]
        split_ifs with hlt
        · rw [Pi.single_eq_of_ne (fun hfin ↦ hmn (congrArg Fin.val hfin)), mul_zero]
        · rfl)
    (hom_ext fun k ↦ LinearMap.ext fun v ↦ by
      have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℤ) := by
        ext j
        simp [Pi.single_apply]
      rw [hv]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, map_sum,
        map_smul, lift_of]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (v i • ·) ?_
      have hsingle : finToFinsupp k (Pi.single i 1) = Finsupp.single (i : ℕ) 1 := by
        ext n
        simp only [finToFinsupp_apply, Finsupp.single_apply]
        by_cases hni : (i : ℕ) = n
        · subst hni
          rw [dite_eq_left i.isLt, ite_eq_left rfl, Pi.single_eq_same]
        · rw [ite_eq_right hni]
          split_ifs with hn
          · have hne : (⟨n, hn⟩ : Fin k) ≠ i := fun hfin ↦ hni (congrArg Fin.val hfin).symm
            exact Pi.single_eq_of_ne hne 1
          · rfl
      rw [hsingle, finsuppToDirectLimitFin, Finsupp.linearCombination_single, one_smul]
      have hpush : finZeroExtend ((i : ℕ) + 1) k i.isLt (Pi.single (Fin.last (i : ℕ)) 1) =
          Pi.single i 1 := by
        ext j
        simp only [finZeroExtend_apply]
        by_cases hji : j = i
        · subst hji
          rw [dite_eq_left (Nat.lt_succ_self (j : ℕ)), Pi.single_eq_same]
          have hlast : (⟨(j : ℕ), Nat.lt_succ_self (j : ℕ)⟩ : Fin ((j : ℕ) + 1)) =
              Fin.last (j : ℕ) := rfl
          rw [hlast, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hji]
          split_ifs with hj
          · have hne : (⟨(j : ℕ), hj⟩ : Fin ((i : ℕ) + 1)) ≠ Fin.last (i : ℕ) := fun hlast ↦
              hji (Fin.ext ((congrArg Fin.val hlast).trans (Fin.val_last (i : ℕ))))
            exact Pi.single_eq_of_ne hne 1
          · rfl
      rw [← hpush, of_f])

/-- Definitional expansion of `directLimitFinLinearEquivFinsupp` via `DirectLimit.Module.lift`. -/
theorem directLimitFinLinearEquivFinsupp_def
    (z : DirectLimit (fun k ↦ Fin k → ℤ) finZeroExtend) :
    directLimitFinLinearEquivFinsupp z =
      lift ℤ ℕ (fun k ↦ Fin k → ℤ) finZeroExtend finToFinsupp
        (fun k l hkl _ ↦ by
          ext n
          simp only [finToFinsupp_apply, finZeroExtend_apply]
          by_cases hl : n < l
          · rw [dite_eq_left hl]
          · rw [dite_eq_right hl, dite_eq_right (fun hk ↦ hl (lt_of_lt_of_le hk hkl))]) z := by
  rfl

/-- Evaluating `directLimitFinLinearEquivFinsupp` on a stage representative `⟦⟨k, v⟩⟧` applies
`finToFinsupp k`. -/
@[simp, grind =]
theorem directLimitFinLinearEquivFinsupp_mk (k : ℕ) (v : Fin k → ℤ) :
    directLimitFinLinearEquivFinsupp ⟦⟨k, v⟩⟧ = finToFinsupp k v := by
  rfl

/-- Evaluating `directLimitFinLinearEquivFinsupp.symm` on a single basis vector `Finsupp.single n a`
places `a` in the last coordinate of stage `n + 1`. -/
@[simp, grind =]
theorem directLimitFinLinearEquivFinsupp_symm_single (n : ℕ) (a : ℤ) :
    directLimitFinLinearEquivFinsupp.symm (Finsupp.single n a) =
      of ℤ ℕ (fun k ↦ Fin k → ℤ) finZeroExtend (n + 1) (Pi.single (Fin.last n) a) := by
  change finsuppToDirectLimitFin (Finsupp.single n a) = _
  dsimp only [finsuppToDirectLimitFin]
  rw [Finsupp.linearCombination_single, ← map_smul]
  congr 1
  ext j
  simp [Pi.single_apply]

/-- Sharpness of finite generation in
`PaperLib.DirectLimit.Module.exists_eq_comp_of_finitePresentation`:
the inverse isomorphism
`directLimitFinLinearEquivFinsupp.symm : (ℕ →₀ ℤ) →ₗ[ℤ] colim (Fin k → ℤ)` on the infinitely
generated free `ℤ`-module `ℕ →₀ ℤ` factors through no finite stage `Fin k → ℤ`. -/
theorem not_exists_eq_comp_of_finsupp :
    ¬ ∃ (k : ℕ) (ψ : (ℕ →₀ ℤ) →ₗ[ℤ] Fin k → ℤ),
      directLimitFinLinearEquivFinsupp.symm.toLinearMap =
        of ℤ ℕ (fun n ↦ Fin n → ℤ) finZeroExtend k ∘ₗ ψ := by
  rintro ⟨k, ψ, hψ⟩
  have hk := congrArg directLimitFinLinearEquivFinsupp
    (DFunLike.congr_fun hψ (Finsupp.single k 1))
  rw [LinearEquiv.coe_toLinearMap, directLimitFinLinearEquivFinsupp.apply_symm_apply] at hk
  simp only [LinearMap.coe_comp, Function.comp_apply, of_apply,
    directLimitFinLinearEquivFinsupp_mk] at hk
  have hk_at := DFunLike.congr_fun hk k
  simp at hk_at

end Counterexample

end DirectLimit.Module

namespace Module.DirectLimit

open _root_.Module.DirectLimit

section Finite

variable {R ι : Type*} [Semiring R] [Preorder ι] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι]
  {M : Type*} [AddCommMonoid M] [Module R M]

private theorem comp_of_eq_iff [Nonempty ι] {i j : ι} {ψ₁ : M →ₗ[R] G i} {ψ₂ : M →ₗ[R] G j} :
    of R ι G f i ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂ ↔
      _root_.DirectLimit.Module.of R ι G f i ∘ₗ ψ₁ =
        _root_.DirectLimit.Module.of R ι G f j ∘ₗ ψ₂ := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ LinearMap.ext fun m ↦ ?_⟩
  · have hm := congrArg (linearEquiv G f) (DFunLike.congr_fun h m)
    simpa only [LinearMap.coe_comp, Function.comp_apply, linearEquiv_of,
      _root_.DirectLimit.Module.of_apply] using hm
  · apply (linearEquiv G f).injective
    have hm := DFunLike.congr_fun h m
    simpa only [LinearMap.coe_comp, Function.comp_apply, linearEquiv_of,
      _root_.DirectLimit.Module.of_apply] using hm

/-- Two `R`-linear maps from a finitely generated left `R`-module into the same stage `j` of
`Module.DirectLimit G f` become equal in the colimit if and only if they become equal at some stage
`k ≥ j`. -/
theorem comp_eq_comp_iff_of_finite [Module.Finite R M] {j : ι} {ψ₁ ψ₂ : M →ₗ[R] G j} :
    of R ι G f j ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂ ↔
      ∃ k, ∃ hjk : j ≤ k, f j k hjk ∘ₗ ψ₁ = f j k hjk ∘ₗ ψ₂ := by
  have : Nonempty ι := ⟨j⟩
  exact comp_of_eq_iff.trans PaperLib.DirectLimit.Module.comp_eq_comp_iff_of_finite

/-- Two `R`-linear maps from a finitely generated left `R`-module into a stage `j` of
`Module.DirectLimit G f` that agree in the colimit already agree at some later stage `k ≥ j`. -/
theorem exists_comp_eq_comp_of_finite [Module.Finite R M] {j : ι}
    {ψ₁ ψ₂ : M →ₗ[R] G j} (h : of R ι G f j ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂) :
    ∃ k, ∃ hjk : j ≤ k, f j k hjk ∘ₗ ψ₁ = f j k hjk ∘ₗ ψ₂ :=
  comp_eq_comp_iff_of_finite.mp h

/-- Two `R`-linear maps from a finitely generated left `R`-module into stages `i` and `j` of
`Module.DirectLimit G f` become equal in the colimit if and only if they become equal at some
common later stage `k`. -/
theorem comp_eq_comp_iff_of_finite' [Module.Finite R M] {i j : ι}
    {ψ₁ : M →ₗ[R] G i} {ψ₂ : M →ₗ[R] G j} :
    of R ι G f i ∘ₗ ψ₁ = of R ι G f j ∘ₗ ψ₂ ↔
      ∃ k, ∃ (hik : i ≤ k) (hjk : j ≤ k), f i k hik ∘ₗ ψ₁ = f j k hjk ∘ₗ ψ₂ := by
  have : Nonempty ι := ⟨i⟩
  exact comp_of_eq_iff.trans PaperLib.DirectLimit.Module.comp_eq_comp_iff_of_finite'

end Finite

section FinitePresentation

variable {R ι : Type*} [Ring R] [Preorder ι] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Every `R`-linear map from a finitely presented left `R`-module into `Module.DirectLimit G f`
factors through some stage `G i`. -/
theorem exists_eq_comp_of_finitePresentation [Module.FinitePresentation R M]
    (φ : M →ₗ[R] _root_.Module.DirectLimit G f) :
    ∃ i, ∃ ψ : M →ₗ[R] G i, φ = of R ι G f i ∘ₗ ψ := by
  obtain ⟨i, ψ, hψ⟩ :=
    PaperLib.DirectLimit.Module.exists_eq_comp_of_finitePresentation
      ((linearEquiv G f).toLinearMap ∘ₗ φ)
  refine ⟨i, ψ, LinearMap.ext fun m ↦ (linearEquiv G f).injective ?_⟩
  have hm := DFunLike.congr_fun hψ m
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, linearEquiv_of,
    _root_.DirectLimit.Module.of_apply] using hm

end FinitePresentation

end Module.DirectLimit

namespace AlgHom

open _root_.AlgHom
open _root_.DirectLimit.Algebra Algebra.TensorProduct

section Surjective

variable {A ι : Type*} [CommSemiring A] [Preorder ι] {B : ι → Type*}
  [∀ i, CommSemiring (B i)] [∀ i, Algebra A (B i)]
  {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  {S T : Type*} [Semiring S] [Algebra A S] [Semiring T] [Algebra A T]

/-- If the scalar extension of an `A`-algebra homomorphism `φ : S →ₐ[A] T` (with `T` of finite type
over a commutative semiring `A`) to `DirectLimit B f` is surjective, then there exists a stage `i`
such that `lTensor (B k) φ` is surjective for every stage `k ≥ i`. -/
theorem exists_forall_ge_surjective_lTensor_of_finiteType [Algebra.FiniteType A T] (φ : S →ₐ[A] T)
    (hφ : Function.Surjective (lTensor (S := DirectLimit B f) (DirectLimit B f) φ)) :
    ∃ i, ∀ k, i ≤ k → Function.Surjective (lTensor (S := B k) (B k) φ) := by
  classical
  obtain ⟨E, hE⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A T).FG)
  have hlift (e : E) :
      ∃ k, ∃ w : B k ⊗[A] S, lTensor (S := B k) (B k) φ w = 1 ⊗ₜ[A] (e : T) := by
    obtain ⟨u, hu⟩ := hφ (1 ⊗ₜ[A] (e : T))
    obtain ⟨j, v, hv⟩ := _root_.DirectLimit.exists_eq_mk
      (fun i j h ↦ rTensor S (f i j h)) (TauCeti.directLimitLeft f S u)
    have hu' : u = rTensor S (of B f j) v := by
      have hsymm := congrArg (TauCeti.directLimitLeft f S).symm hv
      rw [AlgEquiv.symm_apply_apply] at hsymm
      exact hsymm.trans (TauCeti.directLimitLeft_symm_of S j v)
    have hcolim :
        of (B · ⊗[A] T) (fun i j h ↦ rTensor T (f i j h)) j (lTensor (S := B j) (B j) φ v) =
          of (B · ⊗[A] T) (fun i j h ↦ rTensor T (f i j h)) j (1 ⊗ₜ[A] (e : T)) := by
      rw [← TauCeti.directLimitLeft_rTensor_of T j, ← TauCeti.directLimitLeft_rTensor_of T j]
      congr 1
      rw [← φ.lTensor_rTensor_comm, ← hu', hu, map_tmul, map_one, _root_.AlgHom.id_apply]
    simp only [of_apply] at hcolim
    obtain ⟨k, hjk, _, hk⟩ := Quotient.eq.mp hcolim
    refine ⟨k, rTensor S (f j k hjk) v, ?_⟩
    rw [φ.lTensor_rTensor_comm, hk, map_tmul, map_one, _root_.AlgHom.id_apply]
  choose k w hw using hlift
  obtain ⟨i, hki⟩ := Finite.exists_le k
  refine ⟨i, fun m him ↦ ?_⟩
  let C : Subalgebra (B m) (B m ⊗[A] T) := (lTensor (S := B m) (B m) φ).range
  have hmemT : ∀ t : T, 1 ⊗ₜ[A] t ∈ C := by
    have hadj : (⊤ : Subalgebra A T) ≤
        (C.restrictScalars A).comap (includeRight : T →ₐ[A] B m ⊗[A] T) := by
      rw [← hE, Algebra.adjoin_le_iff]
      intro e he
      have hkm : k ⟨e, he⟩ ≤ m := (hki ⟨e, he⟩).trans him
      refine ⟨rTensor S (f (k ⟨e, he⟩) m hkm) (w ⟨e, he⟩), ?_⟩
      change lTensor (S := B m) (B m) φ _ = 1 ⊗ₜ[A] e
      rw [φ.lTensor_rTensor_comm, hw ⟨e, he⟩, map_tmul, map_one, _root_.AlgHom.id_apply]
    exact fun _ ↦ hadj Algebra.mem_top
  intro x
  change x ∈ C
  induction x using TensorProduct.inductionOn with
  | tmul b t =>
    have hb : b ⊗ₜ[A] (1 : T) ∈ C := ⟨b ⊗ₜ[A] 1, by simp⟩
    have hmul : (b ⊗ₜ[A] (1 : T)) * (1 ⊗ₜ[A] t) = b ⊗ₜ[A] t := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    exact hmul ▸ C.mul_mem hb (hmemT t)
  | add x y hx hy => exact C.add_mem hx hy

/-- If the scalar extension of an `A`-algebra homomorphism `φ : S →ₐ[A] T` (with `T` of finite type
over a commutative semiring `A`) to `DirectLimit B f` is surjective, then `lTensor (B i) φ` is
surjective at some stage `i`. -/
theorem exists_surjective_lTensor_of_finiteType [Algebra.FiniteType A T] (φ : S →ₐ[A] T)
    (hφ : Function.Surjective (lTensor (S := DirectLimit B f) (DirectLimit B f) φ)) :
    ∃ i, Function.Surjective (lTensor (S := B i) (B i) φ) := by
  obtain ⟨i, hi⟩ := exists_forall_ge_surjective_lTensor_of_finiteType φ hφ
  exact ⟨i, hi i le_rfl⟩

end Surjective

section AlgEquiv

variable {A ι : Type*} [CommRing A] [Preorder ι] {B : ι → Type*}
  [∀ i, CommSemiring (B i)] [∀ i, Algebra A (B i)]
  {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]
  {S T : Type*} [CommSemiring S] [Algebra A S] [Semiring T] [Algebra A T]

/-- If the scalar extension of an `A`-algebra homomorphism `φ : S →ₐ[A] T` (with `S` commutative of
finite type and `T` finitely presented over a commutative ring `A`) to `DirectLimit B f` is
bijective, then at some stage `i` it promotes to a `B i`-algebra isomorphism
`B i ⊗[A] S ≃ₐ[B i] B i ⊗[A] T`. -/
theorem exists_algEquiv_lTensor_of_finitePresentation
    [Algebra.FiniteType A S] [Algebra.FinitePresentation A T] (φ : S →ₐ[A] T)
    (hφ : Function.Bijective (lTensor (S := DirectLimit B f) (DirectLimit B f) φ)) :
    ∃ i, ∃ e : B i ⊗[A] S ≃ₐ[B i] B i ⊗[A] T, e.toAlgHom = lTensor (S := B i) (B i) φ := by
  obtain ⟨i, hi⟩ := φ.exists_bijective_lTensor_of_finitePresentation (f := f) hφ
  exact ⟨i, AlgEquiv.ofBijective (lTensor (S := B i) (B i) φ) hi, _root_.AlgHom.ext fun _ ↦ rfl⟩

end AlgEquiv

end AlgHom

namespace DirectLimit.Algebra

open _root_.DirectLimit.Algebra Algebra.TensorProduct TauCeti.DirectLimit.Algebra

section FiniteType

variable {A ι : Type*} [CommSemiring A] [Preorder ι] {B : ι → Type*} [∀ i, Semiring (B i)]
  [∀ i, Algebra A (B i)] {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι] {S : Type*} [Semiring S] [Algebra A S]

/-- Two `A`-algebra homomorphisms from an `A`-algebra `S` of finite type into stages `B i` and
`B j` of a directed colimit of `A`-algebras become equal in `DirectLimit B f` if and only if they
are equalized at some common later stage `k`. -/
theorem comp_eq_comp_iff_of_finiteType [Algebra.FiniteType A S] {i j : ι}
    {ψ₁ : S →ₐ[A] B i} {ψ₂ : S →ₐ[A] B j} :
    (of B f i).comp ψ₁ = (of B f j).comp ψ₂ ↔
      ∃ k, ∃ (hik : i ≤ k) (hjk : j ≤ k), (f i k hik).comp ψ₁ = (f j k hjk).comp ψ₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
    have hm : (of B f m).comp ((f i m him).comp ψ₁) = (of B f m).comp ((f j m hjm).comp ψ₂) := by
      simpa only [← _root_.AlgHom.comp_assoc, of_comp_f] using h
    obtain ⟨k, hmk, hk⟩ := exists_comp_eq_comp_of_finiteType hm
    refine ⟨k, him.trans hmk, hjm.trans hmk, _root_.AlgHom.ext fun s ↦ ?_⟩
    have hs := DFunLike.congr_fun hk s
    simpa only [_root_.AlgHom.comp_apply, DirectedSystem.map_map' f] using hs
  · rintro ⟨k, hik, hjk, hk⟩
    rw [← of_comp_f hik, ← of_comp_f hjk, _root_.AlgHom.comp_assoc, hk,
      ← _root_.AlgHom.comp_assoc]

end FiniteType

section BaseChangeEquiv

variable {A ι : Type*} [CommRing A] [Preorder ι] {B : ι → Type*}
  [∀ i, CommSemiring (B i)] [∀ i, Algebra A (B i)]

private noncomputable def pushStageHom (f : ∀ i j, i ≤ j → B i →ₐ[A] B j)
    {X Y : Type*} [CommSemiring X] [Algebra A X]
    [CommSemiring Y] [Algebra A Y] {i j : ι} (hij : i ≤ j)
    (Ψ : B i ⊗[A] X →ₐ[B i] B i ⊗[A] Y) : B j ⊗[A] X →ₐ[B j] B j ⊗[A] Y :=
  _root_.AlgHom.liftEquiv A (B j) X (B j ⊗[A] Y)
    ((rTensor Y (f i j hij)).comp ((Ψ.restrictScalars A).comp includeRight))

private theorem pushStageHom_comp_rTensor (f : ∀ i j, i ≤ j → B i →ₐ[A] B j)
    {X Y : Type*} [CommSemiring X] [Algebra A X]
    [CommSemiring Y] [Algebra A Y] {i j : ι} (hij : i ≤ j)
    (Ψ : B i ⊗[A] X →ₐ[B i] B i ⊗[A] Y) :
    ((pushStageHom f hij Ψ).restrictScalars A).comp (rTensor X (f i j hij)) =
      (rTensor Y (f i j hij)).comp (Ψ.restrictScalars A) := by
  refine Algebra.TensorProduct.ext (_root_.AlgHom.ext fun b ↦ ?_)
    (_root_.AlgHom.ext fun _ ↦ ?_)
  · have hb1 : pushStageHom f hij Ψ (f i j hij b ⊗ₜ[A] 1) = f i j hij b ⊗ₜ[A] 1 := by
      simpa using (pushStageHom f hij Ψ).commutes (f i j hij b)
    have hb2 : Ψ (b ⊗ₜ[A] 1) = b ⊗ₜ[A] 1 := by simpa using Ψ.commutes b
    simp only [_root_.AlgHom.comp_apply, includeLeft_apply, _root_.AlgHom.coe_restrictScalars',
      map_tmul, _root_.AlgHom.id_apply, hb1, hb2]
  · simp only [pushStageHom, _root_.AlgHom.comp_apply, includeRight_apply,
      _root_.AlgHom.coe_restrictScalars', map_tmul, map_one, _root_.AlgHom.id_apply,
      _root_.AlgHom.liftEquiv_tmul, one_smul]

variable {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]

private theorem colimit_comp_pushStageHom {X Y : Type*} [CommSemiring X] [Algebra A X]
    [CommSemiring Y] [Algebra A Y]
    {Φ : DirectLimit B f ⊗[A] X →ₐ[DirectLimit B f] DirectLimit B f ⊗[A] Y}
    {i j : ι} (hij : i ≤ j) {Ψ : B i ⊗[A] X →ₐ[B i] B i ⊗[A] Y}
    (hΨ : (Φ.restrictScalars A).comp (rTensor X (of B f i)) =
      (rTensor Y (of B f i)).comp (Ψ.restrictScalars A)) :
    (Φ.restrictScalars A).comp (rTensor X (of B f j)) =
      (rTensor Y (of B f j)).comp ((pushStageHom f hij Ψ).restrictScalars A) := by
  refine Algebra.TensorProduct.ext (_root_.AlgHom.ext fun b ↦ ?_)
    (_root_.AlgHom.ext fun x ↦ ?_)
  · have hb1 : Φ (of B f j b ⊗ₜ[A] 1) = of B f j b ⊗ₜ[A] 1 := by
      simpa using Φ.commutes (of B f j b)
    have hb2 : pushStageHom f hij Ψ (b ⊗ₜ[A] 1) = b ⊗ₜ[A] 1 := by
      simpa using (pushStageHom f hij Ψ).commutes b
    simp only [_root_.AlgHom.comp_apply, includeLeft_apply, _root_.AlgHom.coe_restrictScalars',
      map_tmul, _root_.AlgHom.id_apply, hb1, hb2]
  · have hx := DFunLike.congr_fun hΨ (1 ⊗ₜ[A] x)
    have hof_x : rTensor Y (of B f j) (rTensor Y (f i j hij) (Ψ (1 ⊗ₜ[A] x))) =
        rTensor Y (of B f i) (Ψ (1 ⊗ₜ[A] x)) := by
      induction Ψ (1 ⊗ₜ[A] x) using TensorProduct.inductionOn with
      | tmul b y => simp
      | add u v hu hv => simp [hu, hv]
    simp only [pushStageHom, _root_.AlgHom.comp_apply, includeRight_apply,
      _root_.AlgHom.coe_restrictScalars', map_tmul, map_one, _root_.AlgHom.id_apply,
      _root_.AlgHom.liftEquiv_tmul, one_smul] at hx ⊢
    exact hx.trans hof_x.symm

/-- **Spreading out base-change algebra isomorphisms.** Over a commutative ring `A`, let `S` and `T`
be finitely presented commutative `A`-algebras and let `R = DirectLimit B f` be the colimit of a
directed system of commutative `A`-algebras. Every `R`-algebra isomorphism
`Φ : R ⊗[A] S ≃ₐ[R] R ⊗[A] T` descends at some stage `i` to a `B i`-algebra isomorphism
`Ψ : B i ⊗[A] S ≃ₐ[B i] B i ⊗[A] T` whose base change along `of B f i : B i →ₐ[A] R` is `Φ`. -/
theorem exists_algEquiv_baseChange_of_finitePresentation
    {S T : Type*} [CommSemiring S] [Algebra A S] [CommSemiring T] [Algebra A T]
    [Algebra.FinitePresentation A S] [Algebra.FinitePresentation A T]
    (Φ : DirectLimit B f ⊗[A] S ≃ₐ[DirectLimit B f] DirectLimit B f ⊗[A] T) :
    ∃ i, ∃ Ψ : B i ⊗[A] S ≃ₐ[B i] B i ⊗[A] T,
      (Φ.toAlgHom.restrictScalars A).comp (rTensor S (of B f i)) =
        (rTensor T (of B f i)).comp (Ψ.toAlgHom.restrictScalars A) := by
  have : Algebra.FiniteType A S := by
    obtain ⟨n, π, hπ, _⟩ := Algebra.FinitePresentation.out (R := A) (A := S)
    exact Algebra.FiniteType.of_surjective π hπ
  have : Algebra.FiniteType A T := by
    obtain ⟨n, π, hπ, _⟩ := Algebra.FinitePresentation.out (R := A) (A := T)
    exact Algebra.FiniteType.of_surjective π hπ
  obtain ⟨i₁, Ψ₁, hΨ₁⟩ :=
    exists_restrictScalars_comp_rTensor_eq_of_finitePresentation T Φ.toAlgHom
  obtain ⟨i₂, Θ₂, hΘ₂⟩ :=
    exists_restrictScalars_comp_rTensor_eq_of_finitePresentation S Φ.symm.toAlgHom
  obtain ⟨j, hi₁j, hi₂j⟩ := exists_ge_ge i₁ i₂
  let Ψj := pushStageHom f hi₁j Ψ₁
  let Θj := pushStageHom f hi₂j Θ₂
  have hΨj := colimit_comp_pushStageHom hi₁j hΨ₁
  have hΘj := colimit_comp_pushStageHom hi₂j hΘ₂
  have hleft_colim :
      (rTensor S (of B f j)).comp ((Θj.comp Ψj).restrictScalars A) =
        (rTensor S (of B f j)).comp ((_root_.AlgHom.id (B j) (B j ⊗[A] S)).restrictScalars A) :=
    _root_.AlgHom.ext fun z ↦ by
      have h1 := DFunLike.congr_fun hΘj (Ψj z)
      have h2 := DFunLike.congr_fun hΨj z
      simp only [_root_.AlgHom.comp_apply, _root_.AlgHom.coe_restrictScalars',
        _root_.AlgHom.id_apply, AlgEquiv.coe_toAlgHom] at h1 h2 ⊢
      rw [← h1, ← h2, Φ.symm_apply_apply]
  have hright_colim :
      (rTensor T (of B f j)).comp ((Ψj.comp Θj).restrictScalars A) =
        (rTensor T (of B f j)).comp ((_root_.AlgHom.id (B j) (B j ⊗[A] T)).restrictScalars A) :=
    _root_.AlgHom.ext fun z ↦ by
      have h1 := DFunLike.congr_fun hΨj (Θj z)
      have h2 := DFunLike.congr_fun hΘj z
      simp only [_root_.AlgHom.comp_apply, _root_.AlgHom.coe_restrictScalars',
        _root_.AlgHom.id_apply, AlgEquiv.coe_toAlgHom] at h1 h2 ⊢
      rw [← h1, ← h2, Φ.apply_symm_apply]
  obtain ⟨k₁, hjk₁, hk₁⟩ := exists_rTensor_comp_restrictScalars_eq_of_finiteType S hleft_colim
  obtain ⟨k₂, hjk₂, hk₂⟩ := exists_rTensor_comp_restrictScalars_eq_of_finiteType T hright_colim
  obtain ⟨i, hk₁i, hk₂i⟩ := exists_ge_ge k₁ k₂
  let hji : j ≤ i := hjk₁.trans hk₁i
  have hli := TauCeti.rTensor_comp_eq_of_le (f := f) hk₁ hk₁i
  have hri := TauCeti.rTensor_comp_eq_of_le (f := f) hk₂ hk₂i
  let Ψi := pushStageHom f hji Ψj
  let Θi := pushStageHom f hji Θj
  have hleft : Θi.comp Ψi = _root_.AlgHom.id (B i) (B i ⊗[A] S) := by
    ext s
    have hn1 := DFunLike.congr_fun (pushStageHom_comp_rTensor f hji Θj) (Ψj (1 ⊗ₜ[A] s))
    have hn2 := DFunLike.congr_fun (pushStageHom_comp_rTensor f hji Ψj) (1 ⊗ₜ[A] s)
    have heq := DFunLike.congr_fun hli (1 ⊗ₜ[A] s)
    simp only [_root_.AlgHom.comp_apply, includeRight_apply, _root_.AlgHom.coe_restrictScalars',
      _root_.AlgHom.id_apply, map_tmul, map_one] at hn1 hn2 heq ⊢
    rw [hn2, hn1, heq]
  have hright : Ψi.comp Θi = _root_.AlgHom.id (B i) (B i ⊗[A] T) := by
    ext t
    have hn1 := DFunLike.congr_fun (pushStageHom_comp_rTensor f hji Ψj) (Θj (1 ⊗ₜ[A] t))
    have hn2 := DFunLike.congr_fun (pushStageHom_comp_rTensor f hji Θj) (1 ⊗ₜ[A] t)
    have heq := DFunLike.congr_fun hri (1 ⊗ₜ[A] t)
    simp only [_root_.AlgHom.comp_apply, includeRight_apply, _root_.AlgHom.coe_restrictScalars',
      _root_.AlgHom.id_apply, map_tmul, map_one] at hn1 hn2 heq ⊢
    rw [hn2, hn1, heq]
  exact ⟨i, AlgEquiv.ofAlgHom Ψi Θi hright hleft, colimit_comp_pushStageHom hji hΨj⟩

end BaseChangeEquiv

section Witness

/-- The constant family of `A`-algebras with identity transition maps forms a directed system. -/
scoped instance instDirectedSystemConst {A ι C : Type*} [CommSemiring A] [Preorder ι] [Semiring C]
    [Algebra A C] : DirectedSystem (fun _ : ι ↦ C) (fun _ _ _ ↦ _root_.AlgHom.id A C) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- Active nontriviality witness for
`PaperLib.DirectLimit.Algebra.exists_algEquiv_baseChange_of_finitePresentation` on the constant
directed system `fun _ : ℕ ↦ ℤ` and the finitely presented polynomial algebra `Polynomial ℤ`,
descending the non-identity shift automorphism `X ↦ X + 1` to a finite stage. -/
theorem exists_nontrivial_algEquiv_baseChange_polynomial :
    Nontrivial
        (DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ] Polynomial ℤ) ∧
      ∃ (Φ : DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ] Polynomial ℤ
          ≃ₐ[DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ)]
          DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ] Polynomial ℤ)
        (i : ℕ) (Ψ : ℤ ⊗[ℤ] Polynomial ℤ ≃ₐ[ℤ] ℤ ⊗[ℤ] Polynomial ℤ),
        Φ ≠ AlgEquiv.refl ∧ Ψ ≠ AlgEquiv.refl ∧
          (Φ.toAlgHom.restrictScalars ℤ).comp
              (rTensor (Polynomial ℤ) (of (fun _ : ℕ ↦ ℤ)
                (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) i)) =
            (rTensor (Polynomial ℤ) (of (fun _ : ℕ ↦ ℤ)
                (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) i)).comp
              (Ψ.toAlgHom.restrictScalars ℤ) := by
  let shift : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℤ))
      (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℤ))
      (Polynomial.algHom_ext (by simp))
      (Polynomial.algHom_ext (by simp))
  let Φ : DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ] Polynomial ℤ
      ≃ₐ[DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ)]
      DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ] Polynomial ℤ :=
    AlgEquiv.ofAlgHom
      (lTensor (S := DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ))
        (DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ)) shift.toAlgHom)
      (lTensor (S := DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ))
        (DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ)) shift.symm.toAlgHom)
      (by ext; simp [shift])
      (by ext; simp [shift])
  let evalColim : DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) →ₐ[ℤ] ℤ :=
    lift (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ℤ
      (fun _ ↦ _root_.AlgHom.id ℤ ℤ) fun _ _ _ _ ↦ rfl
  let proj : DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ] Polynomial ℤ →ₐ[ℤ]
      Polynomial ℤ :=
    (Algebra.TensorProduct.lid ℤ (Polynomial ℤ)).toAlgHom.comp (rTensor (Polynomial ℤ) evalColim)
  have hΦ_ne : Φ ≠ AlgEquiv.refl := by
    intro hΦ
    have hx0 := DFunLike.congr_fun (congrArg AlgEquiv.toAlgHom hΦ) (1 ⊗ₜ[ℤ] Polynomial.X)
    have hx := congrArg (fun z ↦ Polynomial.eval 0 (proj z)) hx0
    simp [Φ, shift, proj, evalColim] at hx
  have hNontriv :
      Nontrivial (DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) ⊗[ℤ]
        Polynomial ℤ) :=
    ⟨Φ (1 ⊗ₜ[ℤ] Polynomial.X), 1 ⊗ₜ[ℤ] Polynomial.X, fun heq ↦ by
      have hx := congrArg (fun z ↦ Polynomial.eval 0 (proj z)) heq
      simp [Φ, shift, proj, evalColim] at hx⟩
  obtain ⟨i, Ψ, hΨ⟩ := exists_algEquiv_baseChange_of_finitePresentation
    (B := fun _ : ℕ ↦ ℤ) (f := fun _ _ _ ↦ _root_.AlgHom.id ℤ ℤ) Φ
  have hΨ_ne : Ψ ≠ AlgEquiv.refl := by
    intro hrefl
    have hx := DFunLike.congr_fun hΨ (1 ⊗ₜ[ℤ] Polynomial.X)
    rw [hrefl] at hx
    simp only [_root_.AlgHom.comp_apply, _root_.AlgHom.coe_restrictScalars', map_tmul, map_one,
      _root_.AlgHom.id_apply] at hx
    have hx' := congrArg (fun z ↦ Polynomial.eval 0 (proj z)) hx
    simp [Φ, shift, proj, evalColim] at hx'
  exact ⟨hNontriv, Φ, i, Ψ, hΦ_ne, hΨ_ne, hΨ⟩

end Witness

end DirectLimit.Algebra

end PaperLib
