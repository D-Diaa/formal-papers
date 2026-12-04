module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Flat $p$-adic Base Change, Bounded-Exponent Cokernels, and Lattice Rank Matching

In the comparison between algebraic $K$-groups of rings of integers of number fields following
Quillen (1973) and continuous $p$-adic étale cohomology following Soulé (1979), an additive Chern
character map $f_0 : K \to M$ relates a finitely generated abelian group $K$ (whose rational rank
is governed by Borel's regulator theorem) to a finitely generated $\mathbb{Z}_p$-module $M$ (whose
$\mathbb{Q}_p$-dimension is governed by Tate's Euler–Poincaré formula). This module develops the
four $p$-adic linear-algebraic pillars that convert bounded $p^c$-exponent cokernel control and
rank equality into rational bijectivity and integral kernel/cokernel finiteness under standard Lean
axioms:

1. **Flat $\mathbb{Z} \to \mathbb{Z}_p \to \mathbb{Q}_p$ base change and rank invariance**:
   canonical $\mathbb{Q}_p$-linear cancellation equivalences for iterated scalar extensions, exact
   rank equality $\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}} K) =
   \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} K)$, preservation of module finiteness, and
   rational vanishing of torsion summands.
2. **Universal $p$-adic and rational extension of lattice maps**:
   unique $\mathbb{Z}_p$-linear lift `padicLiftHom`, $\mathbb{Q}_p$-linear rationalization
   `padicRatHom`, bundled morphism carrier `PadicLatticeMap` with its $\mathbb{Z}_p$-linear
   Hom–tensor adjunction `PadicLatticeMap.liftLinearEquiv`, functoriality, and product stability.
3. **Bounded $p^c$-exponent cokernels, Nakayama mod-$p$ surjectivity, and torsion control**:
   rational surjectivity and finite integral cokernels from $p^c M \subseteq \mathrm{im}(g)$,
   Nakayama mod-$p$ and mod-$p^k$ surjectivity over the local ring $\mathbb{Z}_p$, finiteness of
   finitely generated $\mathbb{Z}_p$-modules of $\mathbb{Q}_p$-rank zero, and rank-matching
   bijectivity with finite integral kernel.
4. **Concrete $0$-axiom lattice producers and hypothesis sharpness**:
   rank-$1$, rank-$r$, torsion-split $\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$, and bitorsion
   models, paired with counterexamples establishing sharpness of finite generation over
   $\mathbb{Z}_p$, exponent positivity, and maximal-ideal membership in $(p)$.

## Main declarations

* `AlgebraicKTheory.padicBaseChangeAssocEquiv`, `AlgebraicKTheory.padicRatBaseChangeEquiv`,
  `AlgebraicKTheory.padicBaseChangeRatToIteratedEquiv`: canonical $\mathbb{Q}_p$-linear
  cancellation equivalences for $\mathbb{Z} \to \mathbb{Z}_p \to \mathbb{Q}_p$ and
  $\mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}_p$.
* `AlgebraicKTheory.finrank_padic_tensor_eq_finrank_rat_tensor`,
  `AlgebraicKTheory.padicBaseChange_finrank_iterated_eq_rat`,
  `AlgebraicKTheory.padicBaseChange_rank_eq_rat`, `AlgebraicKTheory.padicBaseChange_moduleFinite`,
  `AlgebraicKTheory.padicBaseChange_finiteDimensional`,
  `AlgebraicKTheory.padicBaseChange_iterated_finiteDimensional`: exact rank invariance and
  finiteness transfer under $p$-adic scalar extension.
* `AlgebraicKTheory.padicLiftHom`, `AlgebraicKTheory.padicRatHom`,
  `AlgebraicKTheory.PadicLatticeMap`, `AlgebraicKTheory.PadicLatticeMap.liftLinearEquiv`:
  universal $\mathbb{Z}_p$-linear lift, $\mathbb{Q}_p$-linear rationalization, bundled lattice
  morphism carrier, and $\mathbb{Z}_p$-linear Hom–tensor adjunction.
* `AlgebraicKTheory.boundedCokernel_surjective_baseChange`,
  `AlgebraicKTheory.boundedCokernel_finite_quotient`,
  `AlgebraicKTheory.boundedCokernel_finite_of_finrank_zero`,
  `AlgebraicKTheory.boundedCokernel_bijective_padicRatHom_of_finrank_eq`,
  `AlgebraicKTheory.boundedCokernel_finite_liftKer_of_finrank_eq`: rational surjectivity, integral
  cokernel finiteness, zero-rank finiteness, and rank-matching bijectivity with finite kernel.
* `AlgebraicKTheory.padicNakayama_range_eq_top`, `AlgebraicKTheory.padicNakayama_surjective`,
  `AlgebraicKTheory.padicNakayama_surjective_of_pow`: Nakayama mod-$p$ and mod-$p^k$ surjectivity.
* `AlgebraicKTheory.PadicLatticeMap.intPowCast`, `AlgebraicKTheory.PadicLatticeMap.freePiPowCast`,
  `AlgebraicKTheory.PadicLatticeMap.torsionProdPowCast`,
  `AlgebraicKTheory.PadicLatticeMap.bitorsionPowCast`,
  `AlgebraicKTheory.padicNakayama_not_surjective_without_finite`,
  `AlgebraicKTheory.boundedCokernel_not_finite_quotient_without_finite`: concrete $0$-axiom ground
  producers and hypothesis-sharpness counterexamples.

## Source correspondence

* Canonical literature references:
  * C. Soulé (1979), *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
    Invent. Math. 55, 251–295.
  * D. Quillen (1973), *Finite generation of the groups $K_i$ of rings of integers of number
    fields*, Springer Lecture Notes in Math. 341, 179–198.
-/

@[expose] public section

open scoped TensorProduct

namespace AlgebraicKTheory

noncomputable section

universe u v w

/-! ### 1. Flat $\mathbb{Z} \to \mathbb{Z}_p \to \mathbb{Q}_p$ Base Change & Rank Invariance -/

section BaseChange

variable (p : ℕ) [Fact p.Prime]

/-- Canonical $\mathbb{Q}_p$-linear cancellation equivalence identifying
$\mathbb{Q}_p \otimes_{\mathbb{Z}_p} (\mathbb{Z}_p \otimes_{\mathbb{Z}} K)$ with
$\mathbb{Q}_p \otimes_{\mathbb{Z}} K$ (`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeAssocEquiv (K : Type u) [AddCommGroup K] :
    (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K)) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] K) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] K

/-- Pure-tensor evaluation of `padicBaseChangeAssocEquiv`. -/
theorem padicBaseChangeAssocEquiv_tmul {K : Type u} [AddCommGroup K] (q : ℚ_[p]) (z : ℤ_[p])
    (k : K) : padicBaseChangeAssocEquiv p K (q ⊗ₜ[ℤ_[p]] (z ⊗ₜ[ℤ] k)) = (z • q) ⊗ₜ[ℤ] k := rfl

/-- Pure-tensor evaluation of `(padicBaseChangeAssocEquiv p K).symm`. -/
theorem padicBaseChangeAssocEquiv_symm_tmul {K : Type u} [AddCommGroup K] (q : ℚ_[p]) (k : K) :
    (padicBaseChangeAssocEquiv p K).symm (q ⊗ₜ[ℤ] k) = q ⊗ₜ[ℤ_[p]] (1 ⊗ₜ[ℤ] k) := rfl

/-- Canonical $\mathbb{Q}_p$-linear cancellation equivalence identifying
$\mathbb{Q}_p \otimes_{\mathbb{Q}} (\mathbb{Q} \otimes_{\mathbb{Z}} K)$ with
$\mathbb{Q}_p \otimes_{\mathbb{Z}} K$ (`\label{def:padic-base-change-equivs}`). -/
def padicRatBaseChangeEquiv (K : Type u) [AddCommGroup K] :
    (ℚ_[p] ⊗[ℚ] (ℚ ⊗[ℤ] K)) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] K) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[p] ℚ_[p] K

/-- Pure-tensor evaluation of `padicRatBaseChangeEquiv`. -/
theorem padicRatBaseChangeEquiv_tmul {K : Type u} [AddCommGroup K] (q : ℚ_[p]) (r : ℚ) (k : K) :
    padicRatBaseChangeEquiv p K (q ⊗ₜ[ℚ] (r ⊗ₜ[ℤ] k)) = (r • q) ⊗ₜ[ℤ] k := rfl

/-- Pure-tensor evaluation of `(padicRatBaseChangeEquiv p K).symm`. -/
theorem padicRatBaseChangeEquiv_symm_tmul {K : Type u} [AddCommGroup K] (q : ℚ_[p]) (k : K) :
    (padicRatBaseChangeEquiv p K).symm (q ⊗ₜ[ℤ] k) = q ⊗ₜ[ℚ] (1 ⊗ₜ[ℤ] k) := rfl

/-- Composite $\mathbb{Q}_p$-linear equivalence comparing rational base change directly with
iterated $p$-adic base change (`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeRatToIteratedEquiv (K : Type u) [AddCommGroup K] :
    (ℚ_[p] ⊗[ℚ] (ℚ ⊗[ℤ] K)) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K)) :=
  (padicRatBaseChangeEquiv p K).trans (padicBaseChangeAssocEquiv p K).symm

/-- Pure-tensor formula for `padicBaseChangeRatToIteratedEquiv`. -/
theorem padicBaseChangeRatToIteratedEquiv_tmul {K : Type u} [AddCommGroup K] (q : ℚ_[p]) (r : ℚ)
    (k : K) : padicBaseChangeRatToIteratedEquiv p K (q ⊗ₜ[ℚ] (r ⊗ₜ[ℤ] k)) =
      (r • q) ⊗ₜ[ℤ_[p]] (1 ⊗ₜ[ℤ] k) := rfl

/-- Naturality of `padicBaseChangeAssocEquiv` along `α : K →+ K'`. -/
theorem padicBaseChangeAssocEquiv_naturality {K : Type u} {K' : Type v}
    [AddCommGroup K] [AddCommGroup K'] (α : K →+ K') :
    (LinearMap.baseChange ℚ_[p] α.toIntLinearMap).comp (padicBaseChangeAssocEquiv p K).toLinearMap =
      (padicBaseChangeAssocEquiv p K').toLinearMap.comp
        (LinearMap.baseChange ℚ_[p] (LinearMap.baseChange ℤ_[p] α.toIntLinearMap)) := by
  ext
  simp [padicBaseChangeAssocEquiv]

/-- Naturality of `padicRatBaseChangeEquiv` along `α : K →+ K'`. -/
theorem padicRatBaseChangeEquiv_naturality {K : Type u} {K' : Type v}
    [AddCommGroup K] [AddCommGroup K'] (α : K →+ K') :
    (LinearMap.baseChange ℚ_[p] α.toIntLinearMap).comp (padicRatBaseChangeEquiv p K).toLinearMap =
      (padicRatBaseChangeEquiv p K').toLinearMap.comp
        (LinearMap.baseChange ℚ_[p] (LinearMap.baseChange ℚ α.toIntLinearMap)) := by
  ext
  simp [padicRatBaseChangeEquiv]

/-- Binary-product distributivity of $\mathbb{Z}_p \otimes_{\mathbb{Z}} -$
(`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeIntProdEquiv (K₁ : Type u) (K₂ : Type v) [AddCommGroup K₁] [AddCommGroup K₂] :
    (ℤ_[p] ⊗[ℤ] (K₁ × K₂)) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K₁) × (ℤ_[p] ⊗[ℤ] K₂) :=
  TensorProduct.prodRight ℤ ℤ_[p] ℤ_[p] K₁ K₂

/-- Binary-product distributivity of $\mathbb{Q}_p \otimes_{\mathbb{Z}} -$
(`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeRatProdEquiv (K₁ : Type u) (K₂ : Type v) [AddCommGroup K₁] [AddCommGroup K₂] :
    (ℚ_[p] ⊗[ℤ] (K₁ × K₂)) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] K₁) × (ℚ_[p] ⊗[ℤ] K₂) :=
  TensorProduct.prodRight ℤ ℚ_[p] ℚ_[p] K₁ K₂

/-- Binary-product distributivity of $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} -$ on
$\mathbb{Z}_p$-modules (`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeModProdEquiv (M₁ : Type u) (M₂ : Type v)
    [AddCommGroup M₁] [Module ℤ_[p] M₁] [AddCommGroup M₂] [Module ℤ_[p] M₂] :
    (ℚ_[p] ⊗[ℤ_[p]] (M₁ × M₂)) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M₁) × (ℚ_[p] ⊗[ℤ_[p]] M₂) :=
  TensorProduct.prodRight ℤ_[p] ℚ_[p] ℚ_[p] M₁ M₂

/-- Finite-product distributivity of $\mathbb{Z}_p \otimes_{\mathbb{Z}} -$
(`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeIntPiEquiv {ι : Type u} [Fintype ι] (K : ι → Type v) [∀ i, AddCommGroup (K i)] :
    (ℤ_[p] ⊗[ℤ] (∀ i, K i)) ≃ₗ[ℤ_[p]] ∀ i, (ℤ_[p] ⊗[ℤ] K i) := by
  classical
  exact TensorProduct.piRight ℤ ℤ_[p] ℤ_[p] K

/-- Finite-product distributivity of $\mathbb{Q}_p \otimes_{\mathbb{Z}} -$
(`\label{def:padic-base-change-equivs}`). -/
def padicBaseChangeRatPiEquiv {ι : Type u} [Fintype ι] (K : ι → Type v) [∀ i, AddCommGroup (K i)] :
    (ℚ_[p] ⊗[ℤ] (∀ i, K i)) ≃ₗ[ℚ_[p]] ∀ i, (ℚ_[p] ⊗[ℤ] K i) := by
  classical
  exact TensorProduct.piRight ℤ ℚ_[p] ℚ_[p] K

/-- **Exact $p$-adic vs. rational rank invariance**: $\dim_{\mathbb{Q}_p}(\mathbb{Q}_p
\otimes_{\mathbb{Z}} K) = \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} K)$
(`\label{thm:padic-base-change-finrank}`). -/
theorem finrank_padic_tensor_eq_finrank_rat_tensor (K : Type u) [AddCommGroup K] :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) = Module.finrank ℚ (ℚ ⊗[ℤ] K) := by
  rw [← (padicRatBaseChangeEquiv p K).finrank_eq]
  exact Module.finrank_baseChange

/-- Iterated scalar extension $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} (\mathbb{Z}_p
\otimes_{\mathbb{Z}} K)$ has the same $\mathbb{Q}_p$-dimension as
$\mathbb{Q}_p \otimes_{\mathbb{Z}} K$ (`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_finrank_iterated_eq_padic (K : Type u) [AddCommGroup K] :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K)) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) :=
  (padicBaseChangeAssocEquiv p K).finrank_eq

/-- Iterated scalar extension $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} (\mathbb{Z}_p
\otimes_{\mathbb{Z}} K)$ has $\mathbb{Q}_p$-dimension equal to
$\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} K)$ (`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_finrank_iterated_eq_rat (K : Type u) [AddCommGroup K] :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K)) =
      Module.finrank ℚ (ℚ ⊗[ℤ] K) := by
  rw [padicBaseChange_finrank_iterated_eq_padic, finrank_padic_tensor_eq_finrank_rat_tensor]

/-- Cardinal-valued rank invariance between $\mathbb{Q}_p \otimes_{\mathbb{Z}} K$ and
$\mathbb{Q} \otimes_{\mathbb{Z}} K$ (`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_rank_eq_rat (K : Type u) [AddCommGroup K] :
    Module.rank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) = Module.rank ℚ (ℚ ⊗[ℤ] K) := by
  rw [← (padicRatBaseChangeEquiv p K).rank_eq, Module.rank_baseChange, Cardinal.lift_uzero]

/-- Base change of a finitely generated abelian group $K$ to $\mathbb{Z}_p$ is finitely generated
over $\mathbb{Z}_p$ (`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_moduleFinite (K : Type u) [AddCommGroup K] [Module.Finite ℤ K] :
    Module.Finite ℤ_[p] (ℤ_[p] ⊗[ℤ] K) := inferInstance

/-- Rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} K$ of a finitely generated abelian group $K$
is finite-dimensional over $\mathbb{Q}$ (`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_rat_finiteDimensional (K : Type u) [AddCommGroup K] [Module.Finite ℤ K] :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] K) := inferInstance

/-- Direct $p$-adic rationalization $\mathbb{Q}_p \otimes_{\mathbb{Z}} K$ of a finitely generated
abelian group $K$ is finite-dimensional over $\mathbb{Q}_p$
(`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_finiteDimensional (K : Type u) [AddCommGroup K] [Module.Finite ℤ K] :
    FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K) := inferInstance

/-- Iterated $p$-adic rationalization $\mathbb{Q}_p \otimes_{\mathbb{Z}_p}
(\mathbb{Z}_p \otimes_{\mathbb{Z}} K)$ of a finitely generated abelian group $K$ is
finite-dimensional over $\mathbb{Q}_p$ (`\label{thm:padic-base-change-finrank}`). -/
theorem padicBaseChange_iterated_finiteDimensional (K : Type u) [AddCommGroup K]
    [Module.Finite ℤ K] :
    FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K)) := inferInstance

/-- Every torsion abelian group $T$ vanishes upon base change to $\mathbb{Q}_p$
(`\label{prop:padic-base-change-torsion-vanishing}`). -/
theorem padicBaseChange_subsingleton_of_torsion {T : Type u} [AddCommGroup T]
    (hT : ∀ t : T, IsOfFinAddOrder t) : Subsingleton (ℚ_[p] ⊗[ℤ] T) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hT t)
    have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hq : q = (n : ℤ) • (q / (n : ℚ_[p])) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn0]
    rw [hq, TensorProduct.smul_tmul, natCast_zsmul, hnt, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Every torsion abelian group $T$ vanishes upon base change to $\mathbb{Q}$
(`\label{prop:padic-base-change-torsion-vanishing}`). -/
theorem padicBaseChange_rat_subsingleton_of_torsion {T : Type u} [AddCommGroup T]
    (hT : ∀ t : T, IsOfFinAddOrder t) : Subsingleton (ℚ ⊗[ℤ] T) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hT t)
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hq : q = (n : ℤ) • (q / (n : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn0]
    rw [hq, TensorProduct.smul_tmul, natCast_zsmul, hnt, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Any finite abelian group $T$ vanishes upon base change to $\mathbb{Q}_p$
(`\label{prop:padic-base-change-torsion-vanishing}`). -/
theorem padicBaseChange_subsingleton_of_finite (T : Type u) [AddCommGroup T] [Finite T] :
    Subsingleton (ℚ_[p] ⊗[ℤ] T) :=
  padicBaseChange_subsingleton_of_torsion p isOfFinAddOrder_of_finite

/-- Adding a torsion abelian direct summand $T$ preserves the rational and $p$-adic rank of $K$
(`\label{prop:padic-base-change-torsion-vanishing}`). -/
theorem padicBaseChange_finrank_prod_torsion (K : Type u) {T : Type v}
    [AddCommGroup K] [AddCommGroup T] (hT : ∀ t : T, IsOfFinAddOrder t) :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] (K × T)) = Module.finrank ℚ (ℚ ⊗[ℤ] K) := by
  have hSub : Subsingleton (ℚ_[p] ⊗[ℤ] T) := padicBaseChange_subsingleton_of_torsion p hT
  let eFst : ((ℚ_[p] ⊗[ℤ] K) × (ℚ_[p] ⊗[ℤ] T)) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] K) :=
    LinearEquiv.ofLinearMap
      (LinearMap.fst ℚ_[p] (ℚ_[p] ⊗[ℤ] K) (ℚ_[p] ⊗[ℤ] T))
      (LinearMap.inl ℚ_[p] (ℚ_[p] ⊗[ℤ] K) (ℚ_[p] ⊗[ℤ] T))
      (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun x ↦ Prod.ext rfl (hSub.elim 0 x.2))
  rw [((padicBaseChangeRatProdEquiv p K T).trans eFst).finrank_eq,
    finrank_padic_tensor_eq_finrank_rat_tensor]

end BaseChange

/-! ### 2. Universal $p$-adic & Rational Extension of Additive Homomorphisms -/

section LatticeMaps

variable (p : ℕ) [Fact p.Prime]

section LiftAndRat

variable {K : Type u} {M : Type v} [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]

/-- Unique $\mathbb{Z}_p$-linear lift $(\mathbb{Z}_p \otimes_{\mathbb{Z}} K) \to_{\mathbb{Z}_p} M$
of $f_0 : K \to+ M$ sending $1 \otimes k \mapsto f_0(k)$ (`\label{def:padic-lift-and-rat-hom}`). -/
def padicLiftHom (f₀ : K →+ M) : (ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z ↦
        { toFun := fun k ↦ z • f₀ k
          map_add' := fun k₁ k₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun n k ↦ by
            simp only [RingHom.id_apply, map_zsmul]
            exact smul_comm z n (f₀ k) }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun k ↦ add_smul z₁ z₂ (f₀ k)
      map_smul' := fun c z ↦ LinearMap.ext fun k ↦ mul_smul c z (f₀ k) }

/-- Pure-tensor evaluation of `padicLiftHom`. -/
theorem padicLiftHom_tmul (f₀ : K →+ M) (z : ℤ_[p]) (k : K) :
    padicLiftHom p f₀ (z ⊗ₜ[ℤ] k) = z • f₀ k := by simp [padicLiftHom]

/-- Unit pure-tensor evaluation of `padicLiftHom`. -/
theorem padicLiftHom_one_tmul (f₀ : K →+ M) (k : K) :
    padicLiftHom p f₀ ((1 : ℤ_[p]) ⊗ₜ[ℤ] k) = f₀ k := by rw [padicLiftHom_tmul, one_smul]

/-- Universal uniqueness of `padicLiftHom` (`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicLiftHom_unique (f₀ : K →+ M) {g : (ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M}
    (hg : ∀ k : K, g ((1 : ℤ_[p]) ⊗ₜ[ℤ] k) = f₀ k) : g = padicLiftHom p f₀ := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  ext k
  simpa [padicLiftHom_one_tmul] using hg k

/-- `padicLiftHom` maps `0` to `0`. -/
@[scoped simp]
theorem padicLiftHom_zero : padicLiftHom p (0 : K →+ M) = 0 :=
  (padicLiftHom_unique p 0 fun _ ↦ rfl).symm

/-- `padicLiftHom` preserves addition. -/
@[scoped simp]
theorem padicLiftHom_add (f₀ g₀ : K →+ M) :
    padicLiftHom p (f₀ + g₀) = padicLiftHom p f₀ + padicLiftHom p g₀ := by
  symm
  refine padicLiftHom_unique p (f₀ + g₀) fun k ↦ ?_
  simp [padicLiftHom_one_tmul]

/-- `padicLiftHom` preserves negation. -/
@[scoped simp]
theorem padicLiftHom_neg (f₀ : K →+ M) : padicLiftHom p (-f₀) = -padicLiftHom p f₀ := by
  symm
  refine padicLiftHom_unique p (-f₀) fun k ↦ ?_
  simp [padicLiftHom_one_tmul]

/-- `padicLiftHom` preserves subtraction. -/
@[scoped simp]
theorem padicLiftHom_sub (f₀ g₀ : K →+ M) :
    padicLiftHom p (f₀ - g₀) = padicLiftHom p f₀ - padicLiftHom p g₀ := by
  rw [sub_eq_add_neg, padicLiftHom_add, padicLiftHom_neg, sub_eq_add_neg]

/-- Rationalization $(\mathbb{Q}_p \otimes_{\mathbb{Z}} K) \to_{\mathbb{Q}_p}
(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M)$ of $f_0 : K \to+ M$
(`\label{def:padic-lift-and-rat-hom}`). -/
def padicRatHom (f₀ : K →+ M) : (ℚ_[p] ⊗[ℤ] K) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  (LinearMap.baseChange ℚ_[p] (padicLiftHom p f₀)).comp
    (padicBaseChangeAssocEquiv p K).symm.toLinearMap

/-- Pure-tensor evaluation of `padicRatHom`. -/
theorem padicRatHom_tmul (f₀ : K →+ M) (q : ℚ_[p]) (k : K) :
    padicRatHom p f₀ (q ⊗ₜ[ℤ] k) = q ⊗ₜ[ℤ_[p]] f₀ k := by
  simp [padicRatHom, padicBaseChangeAssocEquiv_symm_tmul, padicLiftHom_one_tmul]

/-- Unit pure-tensor evaluation of `padicRatHom`. -/
theorem padicRatHom_one_tmul (f₀ : K →+ M) (k : K) :
    padicRatHom p f₀ ((1 : ℚ_[p]) ⊗ₜ[ℤ] k) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] f₀ k :=
  padicRatHom_tmul p f₀ 1 k

/-- Compatibility of `padicRatHom` with `padicBaseChangeAssocEquiv`
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicRatHom_comp_assocEquiv (f₀ : K →+ M) :
    (padicRatHom p f₀).comp (padicBaseChangeAssocEquiv p K).toLinearMap =
      LinearMap.baseChange ℚ_[p] (padicLiftHom p f₀) := by
  ext x
  simp [padicRatHom]

/-- `padicRatHom` maps `0` to `0`. -/
@[scoped simp]
theorem padicRatHom_zero : padicRatHom p (0 : K →+ M) = 0 := by simp [padicRatHom]

/-- `padicRatHom` preserves addition. -/
@[scoped simp]
theorem padicRatHom_add (f₀ g₀ : K →+ M) :
    padicRatHom p (f₀ + g₀) = padicRatHom p f₀ + padicRatHom p g₀ := by
  ext k
  simp [padicRatHom_one_tmul, TensorProduct.tmul_add]

/-- `padicRatHom` preserves negation. -/
@[scoped simp]
theorem padicRatHom_neg (f₀ : K →+ M) : padicRatHom p (-f₀) = -padicRatHom p f₀ := by
  ext k
  simp [padicRatHom_one_tmul, TensorProduct.tmul_neg]

/-- `padicRatHom` preserves subtraction. -/
@[scoped simp]
theorem padicRatHom_sub (f₀ g₀ : K →+ M) :
    padicRatHom p (f₀ - g₀) = padicRatHom p f₀ - padicRatHom p g₀ := by
  rw [sub_eq_add_neg, padicRatHom_add, padicRatHom_neg, sub_eq_add_neg]

end LiftAndRat

/-- Contravariant functoriality of `padicLiftHom` along `α : K' →+ K`
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicLiftHom_comp_addMonoidHom {K' : Type u} {K : Type v} {M : Type w}
    [AddCommGroup K'] [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]
    (f₀ : K →+ M) (α : K' →+ K) :
    padicLiftHom p (f₀.comp α) =
      (padicLiftHom p f₀).comp (LinearMap.baseChange ℤ_[p] α.toIntLinearMap) := by
  symm
  refine padicLiftHom_unique p (f₀.comp α) fun k' ↦ ?_
  simp [padicLiftHom_one_tmul]

/-- Covariant functoriality of `padicLiftHom` along `β : M →ₗ[ℤ_[p]] N`
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicLiftHom_linearMap_comp {K : Type u} {M : Type v} {N : Type w}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]
    (β : M →ₗ[ℤ_[p]] N) (f₀ : K →+ M) :
    padicLiftHom p (β.toAddMonoidHom.comp f₀) = β.comp (padicLiftHom p f₀) := by
  symm
  refine padicLiftHom_unique p (β.toAddMonoidHom.comp f₀) fun k ↦ ?_
  simp [padicLiftHom_one_tmul]

/-- Contravariant functoriality of `padicRatHom` along `α : K' →+ K`
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicRatHom_comp_addMonoidHom {K' : Type u} {K : Type v} {M : Type w}
    [AddCommGroup K'] [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]
    (f₀ : K →+ M) (α : K' →+ K) :
    padicRatHom p (f₀.comp α) =
      (padicRatHom p f₀).comp (LinearMap.baseChange ℚ_[p] α.toIntLinearMap) := by
  ext k'
  simp [padicRatHom_one_tmul]

/-- Covariant functoriality of `padicRatHom` along `β : M →ₗ[ℤ_[p]] N`
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicRatHom_linearMap_comp {K : Type u} {M : Type v} {N : Type w}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]
    (β : M →ₗ[ℤ_[p]] N) (f₀ : K →+ M) :
    padicRatHom p (β.toAddMonoidHom.comp f₀) =
      (LinearMap.baseChange ℚ_[p] β).comp (padicRatHom p f₀) := by
  ext k
  simp [padicRatHom_one_tmul]

/-- Compatibility of `padicLiftHom` with binary direct sums (`Prod`)
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicLiftHom_prodMap {K₁ K₂ : Type u} {M₁ M₂ : Type v}
    [AddCommGroup K₁] [AddCommGroup K₂]
    [AddCommGroup M₁] [Module ℤ_[p] M₁] [AddCommGroup M₂] [Module ℤ_[p] M₂]
    (f₁ : K₁ →+ M₁) (f₂ : K₂ →+ M₂) :
    padicLiftHom p (AddMonoidHom.prodMap f₁ f₂) =
      (LinearMap.prodMap (padicLiftHom p f₁) (padicLiftHom p f₂)).comp
        (padicBaseChangeIntProdEquiv p K₁ K₂).toLinearMap := by
  symm
  refine padicLiftHom_unique p (AddMonoidHom.prodMap f₁ f₂) fun x ↦ ?_
  simp [padicBaseChangeIntProdEquiv, padicLiftHom_one_tmul]
  rfl

/-- Compatibility of `padicRatHom` with binary direct sums (`Prod`)
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicRatHom_prodMap {K₁ K₂ : Type u} {M₁ M₂ : Type v}
    [AddCommGroup K₁] [AddCommGroup K₂]
    [AddCommGroup M₁] [Module ℤ_[p] M₁] [AddCommGroup M₂] [Module ℤ_[p] M₂]
    (f₁ : K₁ →+ M₁) (f₂ : K₂ →+ M₂) :
    (padicBaseChangeModProdEquiv p M₁ M₂).toLinearMap.comp
        (padicRatHom p (AddMonoidHom.prodMap f₁ f₂)) =
      (LinearMap.prodMap (padicRatHom p f₁) (padicRatHom p f₂)).comp
        (padicBaseChangeRatProdEquiv p K₁ K₂).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro x
  simp [padicBaseChangeModProdEquiv, padicBaseChangeRatProdEquiv]
  rfl

/-- Compatibility of `padicLiftHom` with finite direct sums (`Pi`)
(`\label{prop:padic-lift-rat-functoriality}`). -/
theorem padicLiftHom_piMap {ι : Type u} [Fintype ι] {K : ι → Type v} {M : ι → Type w}
    [∀ i, AddCommGroup (K i)] [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ_[p] (M i)]
    (f : ∀ i, K i →+ M i) :
    padicLiftHom p
        { toFun := fun x i ↦ f i (x i)
          map_zero' := by
            ext i
            exact map_zero (f i)
          map_add' := fun x y ↦ by
            ext i
            exact map_add (f i) (x i) (y i) } =
      (LinearMap.pi fun i ↦ (padicLiftHom p (f i)).comp (LinearMap.proj i)).comp
        (padicBaseChangeIntPiEquiv p K).toLinearMap := by
  symm
  refine padicLiftHom_unique p _ fun x ↦ ?_
  ext i
  simp [padicBaseChangeIntPiEquiv, padicLiftHom_one_tmul]

/-- Bundled additive homomorphism from an abelian group $K$ into a $\mathbb{Z}_p$-module $M$,
carrying the $\mathbb{Z}_p$-module structure inherited from $M$
(`\label{def:padic-lift-and-rat-hom}`). -/
structure PadicLatticeMap (K : Type u) (M : Type v)
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] where
  /-- Underlying additive homomorphism `K →+ M`. -/
  toAddMonoidHom : K →+ M

namespace PadicLatticeMap

variable {p}
variable {K : Type u} {M : Type v} [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]

/-- `FunLike` coercion for `PadicLatticeMap` evaluating `toAddMonoidHom`. -/
scoped instance instFunLike : FunLike (PadicLatticeMap p K M) K M where
  coe f := f.toAddMonoidHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` structure on `PadicLatticeMap`. -/
scoped instance instAddMonoidHomClass :
    AddMonoidHomClass (PadicLatticeMap p K M) K M where
  map_add f := f.toAddMonoidHom.map_add
  map_zero f := f.toAddMonoidHom.map_zero

/-- Extensionality for `PadicLatticeMap`. -/
theorem ext {f g : PadicLatticeMap p K M} (h : ∀ k : K, f k = g k) : f = g := DFunLike.ext f g h

/-- Zero `PadicLatticeMap`. -/
scoped instance instZero : Zero (PadicLatticeMap p K M) := ⟨⟨0⟩⟩

/-- Default `Inhabited` instance on `PadicLatticeMap`. -/
scoped instance instInhabited : Inhabited (PadicLatticeMap p K M) := ⟨0⟩

/-- Pointwise addition on `PadicLatticeMap`. -/
scoped instance instAdd : Add (PadicLatticeMap p K M) :=
  ⟨fun f g ↦ ⟨f.toAddMonoidHom + g.toAddMonoidHom⟩⟩

/-- Pointwise negation on `PadicLatticeMap`. -/
scoped instance instNeg : Neg (PadicLatticeMap p K M) :=
  ⟨fun f ↦ ⟨-f.toAddMonoidHom⟩⟩

/-- Pointwise subtraction on `PadicLatticeMap`. -/
scoped instance instSub : Sub (PadicLatticeMap p K M) :=
  ⟨fun f g ↦ ⟨f.toAddMonoidHom - g.toAddMonoidHom⟩⟩

/-- Pointwise $\mathbb{N}$-scalar multiplication on `PadicLatticeMap`. -/
scoped instance instSMulNat : SMul ℕ (PadicLatticeMap p K M) :=
  ⟨fun n f ↦ ⟨n • f.toAddMonoidHom⟩⟩

/-- Pointwise $\mathbb{Z}$-scalar multiplication on `PadicLatticeMap`. -/
scoped instance instSMulInt : SMul ℤ (PadicLatticeMap p K M) :=
  ⟨fun n f ↦ ⟨n • f.toAddMonoidHom⟩⟩

/-- Abelian group structure on `PadicLatticeMap p K M`. -/
scoped instance instAddCommGroup : AddCommGroup (PadicLatticeMap p K M) :=
  Function.Injective.addCommGroup toAddMonoidHom
    (fun f g h ↦ by
      cases f
      cases g
      congr)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- $\mathbb{Z}_p$-module structure on `PadicLatticeMap p K M` via `(c • f) k = c • f k`. -/
scoped instance instModulePadicInt : Module ℤ_[p] (PadicLatticeMap p K M) where
  smul c f :=
    ⟨{ toFun := fun k ↦ c • f k
       map_zero' := by rw [map_zero, smul_zero]
       map_add' := fun x y ↦ by rw [map_add, smul_add] }⟩
  one_smul f := ext fun k ↦ one_smul ℤ_[p] (f k)
  mul_smul a b f := ext fun k ↦ mul_smul a b (f k)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c f g := ext fun k ↦ smul_add c (f k) (g k)
  add_smul a b f := ext fun k ↦ add_smul a b (f k)
  zero_smul f := ext fun k ↦ zero_smul ℤ_[p] (f k)

/-- Underlying `AddMonoidHom` of `0` is `0`. -/
@[scoped simp]
theorem toAddMonoidHom_zero : (0 : PadicLatticeMap p K M).toAddMonoidHom = 0 := rfl

/-- Underlying `AddMonoidHom` of `f + g` is `f.toAddMonoidHom + g.toAddMonoidHom`. -/
@[scoped simp]
theorem toAddMonoidHom_add (f g : PadicLatticeMap p K M) :
    (f + g).toAddMonoidHom = f.toAddMonoidHom + g.toAddMonoidHom := rfl

/-- Pointwise formula for $\mathbb{Z}_p$-scalar multiplication on `PadicLatticeMap`. -/
theorem smul_apply (c : ℤ_[p]) (f : PadicLatticeMap p K M) (k : K) : (c • f) k = c • f k := rfl

/-- Precompose a `PadicLatticeMap` with `α : K' →+ K`. -/
def compRight {K' : Type w} [AddCommGroup K'] (f : PadicLatticeMap p K M) (α : K' →+ K) :
    PadicLatticeMap p K' M := ⟨f.toAddMonoidHom.comp α⟩

/-- Postcompose a `PadicLatticeMap` with `β : M →ₗ[ℤ_[p]] N`. -/
def compLeft {N : Type w} [AddCommGroup N] [Module ℤ_[p] N]
    (β : M →ₗ[ℤ_[p]] N) (f : PadicLatticeMap p K M) : PadicLatticeMap p K N :=
  ⟨β.toAddMonoidHom.comp f.toAddMonoidHom⟩

/-- Direct-sum product of two `PadicLatticeMap`s. -/
def prodMap {K₂ : Type u} {M₂ : Type v} [AddCommGroup K₂] [AddCommGroup M₂] [Module ℤ_[p] M₂]
    (f₁ : PadicLatticeMap p K M) (f₂ : PadicLatticeMap p K₂ M₂) :
    PadicLatticeMap p (K × K₂) (M × M₂) :=
  ⟨AddMonoidHom.prodMap f₁.toAddMonoidHom f₂.toAddMonoidHom⟩

/-- Universal $\mathbb{Z}_p$-linear lift $(\mathbb{Z}_p \otimes_{\mathbb{Z}} K) \to_{\mathbb{Z}_p}
M$ of a `PadicLatticeMap` (`\label{def:padic-lift-and-rat-hom}`). -/
def liftHom (f : PadicLatticeMap p K M) : (ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M :=
  padicLiftHom p f.toAddMonoidHom

/-- Universal $\mathbb{Q}_p$-linear rationalization of a `PadicLatticeMap`
(`\label{def:padic-lift-and-rat-hom}`). -/
def ratHom (f : PadicLatticeMap p K M) : (ℚ_[p] ⊗[ℤ] K) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  padicRatHom p f.toAddMonoidHom

/-- Pure-tensor evaluation of `PadicLatticeMap.liftHom`. -/
theorem liftHom_tmul (f : PadicLatticeMap p K M) (z : ℤ_[p]) (k : K) :
    f.liftHom (z ⊗ₜ[ℤ] k) = z • f k := padicLiftHom_tmul p f.toAddMonoidHom z k

/-- Pure-tensor evaluation of `PadicLatticeMap.ratHom`. -/
theorem ratHom_tmul (f : PadicLatticeMap p K M) (q : ℚ_[p]) (k : K) :
    f.ratHom (q ⊗ₜ[ℤ] k) = q ⊗ₜ[ℤ_[p]] f k := padicRatHom_tmul p f.toAddMonoidHom q k

/-- $\mathbb{Z}_p$-linear Hom–tensor adjunction equivalence identifying `PadicLatticeMap p K M`
with $(\mathbb{Z}_p \otimes_{\mathbb{Z}} K) \to_{\mathbb{Z}_p} M$
(`\label{def:padic-lift-and-rat-hom}`). -/
def liftLinearEquiv : PadicLatticeMap p K M ≃ₗ[ℤ_[p]] ((ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M) where
  toFun := liftHom
  map_add' f g := padicLiftHom_add p f.toAddMonoidHom g.toAddMonoidHom
  map_smul' c f := by
    symm
    refine padicLiftHom_unique p (c • f).toAddMonoidHom fun k ↦ ?_
    rw [LinearMap.smul_apply, liftHom, padicLiftHom_one_tmul]
    rfl
  invFun g :=
    ⟨{ toFun := fun k ↦ g ((1 : ℤ_[p]) ⊗ₜ[ℤ] k)
       map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
       map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add] }⟩
  left_inv f := ext fun k ↦ padicLiftHom_one_tmul p f.toAddMonoidHom k
  right_inv g := (padicLiftHom_unique p _ fun _ ↦ rfl).symm

/-- Forward application of `PadicLatticeMap.liftLinearEquiv` is `liftHom`. -/
theorem liftLinearEquiv_apply (f : PadicLatticeMap p K M) : liftLinearEquiv f = f.liftHom := rfl

/-- Inverse of `PadicLatticeMap.liftLinearEquiv` restricts along `k ↦ 1 ⊗ₜ k`. -/
theorem liftLinearEquiv_symm_apply (g : (ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M) (k : K) :
    (liftLinearEquiv.symm g) k = g ((1 : ℤ_[p]) ⊗ₜ[ℤ] k) := rfl

end PadicLatticeMap

end LatticeMaps

open scoped PadicLatticeMap

/-! ### 3. Bounded $p^c$-Exponent Cokernels, Nakayama Surjectivity, and Torsion Control -/

section BoundedCokernelAndNakayama

variable (p : ℕ) [Fact p.Prime]

private lemma padic_prime_pow_ne_zero (c : ℕ) : ((p : ℚ_[p]) ^ c) ≠ 0 :=
  pow_ne_zero c (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma padic_eq_pow_smul_mul_inv (c : ℕ) (q : ℚ_[p]) :
    q = ((p : ℤ_[p]) ^ c) • (q * ((p : ℚ_[p]) ^ c)⁻¹) := by
  rw [Algebra.smul_def, map_pow, map_natCast, mul_left_comm,
    mul_inv_cancel₀ (padic_prime_pow_ne_zero p c), mul_one]

section LinearMaps

variable {L : Type u} {M : Type v} [AddCommGroup L] [Module ℤ_[p] L]
  [AddCommGroup M] [Module ℤ_[p] M]

/-- **Bounded $p^c$-exponent cokernel implies rational surjectivity**: if $p^c \cdot y \in
\mathrm{im}(g)$ for every $y \in M$, then $\mathrm{id}_{\mathbb{Q}_p} \otimes_{\mathbb{Z}_p} g$ is
surjective (`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_surjective_baseChange (g : L →ₗ[ℤ_[p]] M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range g) :
    Function.Surjective (LinearMap.baseChange ℚ_[p] g) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro w -
  induction w using TensorProduct.inductionOn with
  | tmul q y =>
    obtain ⟨x, hx⟩ := hc y
    refine ⟨(q * ((p : ℚ_[p]) ^ c)⁻¹) ⊗ₜ[ℤ_[p]] x, ?_⟩
    rw [LinearMap.baseChange_tmul, hx, ← TensorProduct.smul_tmul, ← padic_eq_pow_smul_mul_inv p c q]
  | add u v hu hv => exact Submodule.add_mem _ hu hv

/-- Existential wrapper for `boundedCokernel_surjective_baseChange`
(`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_surjective_baseChange_of_exists (g : L →ₗ[ℤ_[p]] M)
    (h : ∃ c : ℕ, ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range g) :
    Function.Surjective (LinearMap.baseChange ℚ_[p] g) := by
  obtain ⟨c, hc⟩ := h
  exact boundedCokernel_surjective_baseChange p g c hc

/-- Every finitely generated $\mathbb{Z}_p$-module $Q$ annihilated by $(p : \mathbb{Z}_p)^c$ is
finite (`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_finite_of_pow_smul_eq_zero {Q : Type u}
    [AddCommGroup Q] [Module ℤ_[p] Q] [Module.Finite ℤ_[p] Q]
    (c : ℕ) (hQ : ∀ q : Q, ((p : ℤ_[p]) ^ c) • q = 0) : Finite Q := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := Q)
  have hpc : NeZero (p ^ c) := ⟨pow_ne_zero c (Fact.out : p.Prime).ne_zero⟩
  let Φ : (s → ZMod (p ^ c)) → Q := fun u ↦ ∑ i : s, ((u i).val : ℤ_[p]) • (i : Q)
  refine Finite.of_surjective Φ fun q ↦ ?_
  obtain ⟨v, -, hv⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : q ∈ _)
  refine ⟨fun i ↦ PadicInt.toZModPow c (v i), ?_⟩
  have hterm : ∀ i : s,
      (((PadicInt.toZModPow c (v i)).val : ℤ_[p]) • (i : Q)) = v i • (i : Q) := by
    intro i
    rw [PadicInt.val_toZModPow_eq_appr]
    obtain ⟨w, hw⟩ := PadicInt.dvd_sub_appr (v i) c
    have hv_eq : v i = ((v i).appr c : ℤ_[p]) + w * (p : ℤ_[p]) ^ c := by
      calc
        v i = ((v i).appr c : ℤ_[p]) + (v i - (v i).appr c) := by ring
        _ = ((v i).appr c : ℤ_[p]) + (p : ℤ_[p]) ^ c * w := by rw [hw]
        _ = ((v i).appr c : ℤ_[p]) + w * (p : ℤ_[p]) ^ c := by ring
    conv_rhs => rw [hv_eq]
    rw [add_smul, mul_smul, hQ (i : Q), smul_zero, add_zero]
  change (∑ i : s, ((PadicInt.toZModPow c (v i)).val : ℤ_[p]) • (i : Q)) = q
  simp_rw [hterm]
  rw [Finset.sum_coe_sort s (fun x ↦ v x • x), hv]

/-- **Bounded $p^c$-exponent cokernel implies finite integral cokernel**: if $M$ is finitely
generated over $\mathbb{Z}_p$ and $p^c \cdot M \subseteq \mathrm{im}(g)$, then $M / \mathrm{im}(g)$
is finite (`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_finite_quotient [Module.Finite ℤ_[p] M] (g : L →ₗ[ℤ_[p]] M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range g) : Finite (M ⧸ LinearMap.range g) := by
  refine boundedCokernel_finite_of_pow_smul_eq_zero p c fun q ↦ ?_
  refine Submodule.Quotient.induction_on _ q fun y ↦ ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact hc y

/-- Existential wrapper for `boundedCokernel_finite_quotient`
(`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_finite_quotient_of_exists [Module.Finite ℤ_[p] M] (g : L →ₗ[ℤ_[p]] M)
    (h : ∃ c : ℕ, ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range g) :
    Finite (M ⧸ LinearMap.range g) := by
  obtain ⟨c, hc⟩ := h
  exact boundedCokernel_finite_quotient p g c hc

private lemma span_range_prime_smul_le_ideal_smul_top :
    Submodule.span ℤ_[p] (Set.range fun m : M ↦ (p : ℤ_[p]) • m) ≤
      Ideal.span {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] M) := by
  rw [Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : ℤ_[p])) Submodule.mem_top

/-- **Nakayama mod-$p$ range criterion over $\mathbb{Z}_p$**: for finitely generated $M$, if
$\top \le \mathrm{im}(g) \sqcup \mathrm{span}_{\mathbb{Z}_p}\{p \cdot m \mid m \in M\}$, then
$\mathrm{im}(g) = \top$ (`\label{thm:padic-nakayama-surjectivity}`). -/
theorem padicNakayama_range_eq_top [Module.Finite ℤ_[p] M] (g : L →ₗ[ℤ_[p]] M)
    (h : ⊤ ≤ LinearMap.range g ⊔ Submodule.span ℤ_[p] (Set.range fun m : M ↦ (p : ℤ_[p]) • m)) :
    LinearMap.range g = ⊤ := by
  have hjac : Ideal.span {(p : ℤ_[p])} ≤ Ring.jacobson ℤ_[p] := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
  have hle : (⊤ : Submodule ℤ_[p] M) ≤
      LinearMap.range g ⊔ Ideal.span {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] M) :=
    h.trans (sup_le_sup_left (span_range_prime_smul_le_ideal_smul_top p) _)
  exact top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hjac hle)

/-- **Nakayama mod-$p$ surjectivity criterion over $\mathbb{Z}_p$**: if $M$ is finitely generated
over $\mathbb{Z}_p$ and $M = \mathrm{im}(g) + p M$, then $g$ is surjective
(`\label{thm:padic-nakayama-surjectivity}`). -/
theorem padicNakayama_surjective [Module.Finite ℤ_[p] M] (g : L →ₗ[ℤ_[p]] M)
    (h : ⊤ ≤ LinearMap.range g ⊔ Submodule.span ℤ_[p] (Set.range fun m : M ↦ (p : ℤ_[p]) • m)) :
    Function.Surjective g :=
  LinearMap.range_eq_top.mp (padicNakayama_range_eq_top p g h)

/-- Mod-$p^k$ ($k \ge 1$) Nakayama surjectivity over $\mathbb{Z}_p$
(`\label{thm:padic-nakayama-surjectivity}`). -/
theorem padicNakayama_surjective_of_pow [Module.Finite ℤ_[p] M] (g : L →ₗ[ℤ_[p]] M)
    {k : ℕ} (hk : 1 ≤ k) (h : ⊤ ≤ LinearMap.range g ⊔
      Submodule.span ℤ_[p] (Set.range fun m : M ↦ ((p : ℤ_[p]) ^ k) • m)) :
    Function.Surjective g := by
  refine padicNakayama_surjective p g (h.trans (sup_le_sup_left ?_ _))
  rw [Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  dsimp only
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_one, mul_smul]
  exact Submodule.subset_span ⟨((p : ℤ_[p]) ^ d) • m, rfl⟩

/-- Pointwise formulation of `padicNakayama_surjective`
(`\label{thm:padic-nakayama-surjectivity}`). -/
theorem padicNakayama_surjective_of_forall_exists [Module.Finite ℤ_[p] M] (g : L →ₗ[ℤ_[p]] M)
    (h : ∀ y : M, ∃ x : L, ∃ z : M, y = g x + (p : ℤ_[p]) • z) : Function.Surjective g := by
  refine padicNakayama_surjective p g fun y _ ↦ ?_
  obtain ⟨x, z, rfl⟩ := h y
  exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.subset_span ⟨z, rfl⟩)

end LinearMaps

/-- Specialization of `boundedCokernel_surjective_baseChange` to `padicRatHom p f₀`
(`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_surjective_padicRatHom {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (f₀ : K →+ M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (padicLiftHom p f₀)) :
    Function.Surjective (padicRatHom p f₀) :=
  (boundedCokernel_surjective_baseChange p (padicLiftHom p f₀) c hc).comp
    (padicBaseChangeAssocEquiv p K).symm.surjective

/-- Specialization of `boundedCokernel_finite_quotient` to `padicLiftHom p f₀`
(`\label{thm:bounded-cokernel-surjective-and-finite}`). -/
theorem boundedCokernel_finite_liftQuotient {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (f₀ : K →+ M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (padicLiftHom p f₀)) :
    Finite (M ⧸ LinearMap.range (padicLiftHom p f₀)) :=
  boundedCokernel_finite_quotient p (padicLiftHom p f₀) c hc

private lemma exists_pow_smul_eq_zero_of_one_tmul_eq_zero {M : Type u}
    [AddCommGroup M] [Module ℤ_[p] M] {m : M} (hm : (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] m = 0) :
    ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • m = 0 := by
  have hmk : TensorProduct.mk ℤ_[p] ℚ_[p] M 1 m = 0 := hm
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[p])
    (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)] at hmk
  obtain ⟨⟨r, hr⟩, hrm⟩ := hmk
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  refine ⟨r.valuation, ?_⟩
  have hpow : (p : ℤ_[p]) ^ r.valuation = ↑(PadicInt.unitCoeff hr0)⁻¹ * r := by
    rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]
    exact PadicInt.unitCoeff_spec hr0
  have hrm' : r • m = 0 := hrm
  rw [hpow, mul_smul, hrm', smul_zero]

/-- If $M$ is finitely generated over $\mathbb{Z}_p$ and $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M$ is
trivial, then $M$ admits a uniform $p^C$-annihilator (`\label{thm:zero-finrank-implies-finite}`). -/
theorem boundedCokernel_exists_pow_smul_eq_zero_of_subsingleton {M : Type u}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (hSub : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M)) : ∃ C : ℕ, ∀ m : M, ((p : ℤ_[p]) ^ C) • m = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := M)
  choose k hk using fun m : M ↦
    exists_pow_smul_eq_zero_of_one_tmul_eq_zero p (hSub.elim ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] m) 0)
  let C : ℕ := s.sup k
  refine ⟨C, ?_⟩
  let N : Submodule ℤ_[p] M := LinearMap.ker (LinearMap.lsmul ℤ_[p] M ((p : ℤ_[p]) ^ C))
  have hsN : (s : Set M) ⊆ (N : Set M) := by
    intro x hx
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hx)
    change ((p : ℤ_[p]) ^ (s.sup k)) • x = 0
    rw [hd, add_comm, pow_add, mul_smul, hk x, smul_zero]
  have htop : N = ⊤ := top_le_iff.mp (hs ▸ Submodule.span_le.mpr hsN)
  exact fun m ↦ (htop ▸ Submodule.mem_top : m ∈ N)

/-- Any finitely generated $\mathbb{Z}_p$-module $M$ with `Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M)` is
finite (`\label{thm:zero-finrank-implies-finite}`). -/
theorem boundedCokernel_finite_of_subsingleton_baseChange {M : Type u}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (hSub : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M)) : Finite M := by
  obtain ⟨C, hC⟩ := boundedCokernel_exists_pow_smul_eq_zero_of_subsingleton p hSub
  exact boundedCokernel_finite_of_pow_smul_eq_zero p C hC

/-- **Zero $\mathbb{Q}_p$-rank implies finiteness**: if $M$ is finitely generated over
$\mathbb{Z}_p$ and $\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M) = 0$, then $M$ is
finite (`\label{thm:zero-finrank-implies-finite}`). -/
theorem boundedCokernel_finite_of_finrank_zero {M : Type u}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (hfin : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) = 0) : Finite M :=
  boundedCokernel_finite_of_subsingleton_baseChange p (Module.finrank_zero_iff.mp hfin)

/-- Complete characterization of finite modules among finitely generated $\mathbb{Z}_p$-modules:
`Finite M` holds iff $\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M) = 0$
(`\label{thm:zero-finrank-implies-finite}`). -/
theorem boundedCokernel_finite_iff_finrank_zero (M : Type u)
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    Finite M ↔ Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) = 0 := by
  refine ⟨fun hFin ↦ ?_, boundedCokernel_finite_of_finrank_zero p⟩
  have : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul q m =>
      obtain ⟨n, hn, hnm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite m)
      have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hq : q = (n : ℤ_[p]) • (q / (n : ℚ_[p])) := by
        rw [Algebra.smul_def, map_natCast, mul_div_cancel₀ _ hn0]
      rw [hq, TensorProduct.smul_tmul, Nat.cast_smul_eq_nsmul, hnm, TensorProduct.tmul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]
  exact Module.finrank_eq_zero_of_subsingleton ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)

/-- Under a bounded $p^c$-exponent cokernel for `padicLiftHom p f₀`,
$\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M) \le
\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} K)$
(`\label{cor:rank-matching-bijective-and-finite-kernel}`). -/
theorem boundedCokernel_finrank_le_rat {K : Type u} {M : Type v}
    [AddCommGroup K] [Module.Finite ℤ K] [AddCommGroup M] [Module ℤ_[p] M]
    (f₀ : K →+ M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (padicLiftHom p f₀)) :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] K) := by
  rw [← finrank_padic_tensor_eq_finrank_rat_tensor p K]
  have hsurj := boundedCokernel_surjective_padicRatHom p f₀ c hc
  have hrk := LinearMap.finrank_range_add_finrank_ker (padicRatHom p f₀)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  omega

/-- **Quillen–Borel–Soulé rank-matching bijectivity**: when $K$ is finitely generated over
$\mathbb{Z}$, $M$ is finitely generated over $\mathbb{Z}_p$, `padicLiftHom p f₀` has bounded
$p^c$-cokernel, and $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} K) =
\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M)$, `padicRatHom p f₀` is bijective
(`\label{cor:rank-matching-bijective-and-finite-kernel}`). -/
theorem boundedCokernel_bijective_padicRatHom_of_finrank_eq {K : Type u} {M : Type v}
    [AddCommGroup K] [Module.Finite ℤ K] [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (f₀ : K →+ M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (padicLiftHom p f₀))
    (hrank : Module.finrank ℚ (ℚ ⊗[ℤ] K) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Function.Bijective (padicRatHom p f₀) := by
  have hsurj := boundedCokernel_surjective_padicRatHom p f₀ c hc
  have hdim : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) := by
    rw [finrank_padic_tensor_eq_finrank_rat_tensor p K, hrank]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- **Integral kernel finiteness under rank matching**: under the hypotheses of
`boundedCokernel_bijective_padicRatHom_of_finrank_eq`, $\ker(\mathrm{padicLiftHom}\ f_0)$ is finite
(`\label{cor:rank-matching-bijective-and-finite-kernel}`). -/
theorem boundedCokernel_finite_liftKer_of_finrank_eq {K : Type u} {M : Type v}
    [AddCommGroup K] [Module.Finite ℤ K] [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (f₀ : K →+ M) (c : ℕ)
    (hc : ∀ y : M, ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (padicLiftHom p f₀))
    (hrank : Module.finrank ℚ (ℚ ⊗[ℤ] K) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Finite (LinearMap.ker (padicLiftHom p f₀)) := by
  have hbij := boundedCokernel_bijective_padicRatHom_of_finrank_eq p f₀ c hc hrank
  have hinj_bc : Function.Injective (LinearMap.baseChange ℚ_[p] (padicLiftHom p f₀)) := by
    rw [← padicRatHom_comp_assocEquiv p f₀]
    exact hbij.1.comp (padicBaseChangeAssocEquiv p K).injective
  have : Module.Finite ℤ_[p] (LinearMap.ker (padicLiftHom p f₀)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker (padicLiftHom p f₀)))
  refine boundedCokernel_finite_of_subsingleton_baseChange p ?_
  refine (subsingleton_iff_forall_eq 0).mpr fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul q x =>
    have hx_img : LinearMap.baseChange ℚ_[p] (padicLiftHom p f₀)
        ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (x : ℤ_[p] ⊗[ℤ] K)) = 0 := by
      rw [LinearMap.baseChange_tmul, x.property, TensorProduct.tmul_zero]
    have hx_zero := hinj_bc (hx_img.trans (map_zero _).symm)
    obtain ⟨k, hkx⟩ := exists_pow_smul_eq_zero_of_one_tmul_eq_zero p hx_zero
    have hkx_sub : ((p : ℤ_[p]) ^ k) • x = 0 := Subtype.ext hkx
    rw [padic_eq_pow_smul_mul_inv p k q, TensorProduct.smul_tmul, hkx_sub, TensorProduct.tmul_zero]
  | add u v hu hv => rw [hu, hv, add_zero]

end BoundedCokernelAndNakayama

/-! ### 4. Concrete $0$-Axiom Ground Producers and Sharpness Counterexamples -/

section GroundProducersAndSharpness

variable (p : ℕ) [Fact p.Prime]

namespace PadicLatticeMap

/-- **Ground Producer 1**: concrete rank-$1$ lattice map $\mathbb{Z} \to \mathbb{Z}_p$ sending
$k \mapsto p^c \cdot k$ (`\label{prop:ground-producer-int-pow}`). -/
def intPowCast (c : ℕ) : PadicLatticeMap p ℤ ℤ_[p] where
  toAddMonoidHom :=
    { toFun := fun k ↦ ((p : ℤ_[p]) ^ c) * (k : ℤ_[p])
      map_zero' := by simp
      map_add' := fun a b ↦ by
        push_cast
        ring }

/-- Evaluation formula for `PadicLatticeMap.intPowCast`. -/
theorem intPowCast_apply (c : ℕ) (k : ℤ) :
    intPowCast p c k = ((p : ℤ_[p]) ^ c) * (k : ℤ_[p]) := rfl

/-- **Ground Producer 2**: concrete rank-$r$ lattice map $(\mathrm{Fin}\ r \to \mathbb{Z}) \to
(\mathrm{Fin}\ r \to \mathbb{Z}_p)$ scaling coordinate $i$ by $p^{c(i)}$
(`\label{prop:ground-producer-free-pi}`). -/
def freePiPowCast (r : ℕ) (c : Fin r → ℕ) :
    PadicLatticeMap p (Fin r → ℤ) (Fin r → ℤ_[p]) where
  toAddMonoidHom :=
    { toFun := fun v i ↦ ((p : ℤ_[p]) ^ c i) * (v i : ℤ_[p])
      map_zero' := by
        funext i
        simp
      map_add' := fun u v ↦ by
        funext i
        simp [Pi.add_apply, Int.cast_add, mul_add] }

/-- Coordinate evaluation formula for `PadicLatticeMap.freePiPowCast`. -/
theorem freePiPowCast_apply (r : ℕ) (c : Fin r → ℕ) (v : Fin r → ℤ) (i : Fin r) :
    freePiPowCast p r c v i = ((p : ℤ_[p]) ^ c i) * (v i : ℤ_[p]) := rfl

/-- **Ground Producer 3**: torsion-split lattice map $\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z} \to
\mathbb{Z}_p$ projecting onto the free $\mathbb{Z}$-summand with $p^c$-scaling
(`\label{prop:ground-producer-torsion-split}`). -/
def torsionProdPowCast (n c : ℕ) : PadicLatticeMap p (ℤ × ZMod n) ℤ_[p] where
  toAddMonoidHom := (intPowCast p c).toAddMonoidHom.comp (AddMonoidHom.fst ℤ (ZMod n))

/-- Evaluation formula for `PadicLatticeMap.torsionProdPowCast`. -/
theorem torsionProdPowCast_apply (n c : ℕ) (x : ℤ × ZMod n) :
    torsionProdPowCast p n c x = ((p : ℤ_[p]) ^ c) * (x.1 : ℤ_[p]) := rfl

/-- **Ground Producer 4**: bitorsion rank-$r$ lattice map
$(\mathrm{Fin}\ r \to \mathbb{Z}) \times \mathbb{Z}/n\mathbb{Z} \to
(\mathrm{Fin}\ r \to \mathbb{Z}_p) \times (\mathbb{Z}_p / (p^d))$
(`\label{prop:ground-producer-torsion-split}`). -/
def bitorsionPowCast (r n c d : ℕ) :
    PadicLatticeMap p ((Fin r → ℤ) × ZMod n)
      ((Fin r → ℤ_[p]) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d})) where
  toAddMonoidHom :=
    (AddMonoidHom.inl (Fin r → ℤ_[p]) (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d})).comp
      ((freePiPowCast p r (fun _ ↦ c)).toAddMonoidHom.comp
        (AddMonoidHom.fst (Fin r → ℤ) (ZMod n)))

end PadicLatticeMap

/-- Range of `(PadicLatticeMap.intPowCast p c).liftHom` contains $p^c \cdot y$ for every
$y \in \mathbb{Z}_p$ (`\label{prop:ground-producer-int-pow}`). -/
theorem boundedCokernel_intPowCast (c : ℕ) (y : ℤ_[p]) :
    ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (PadicLatticeMap.intPowCast p c).liftHom := by
  refine ⟨y ⊗ₜ[ℤ] (1 : ℤ), ?_⟩
  rw [PadicLatticeMap.liftHom_tmul, PadicLatticeMap.intPowCast_apply, Int.cast_one, mul_one,
    smul_eq_mul, smul_eq_mul, mul_comm]

private lemma finrank_rat_tensor_int : Module.finrank ℚ (ℚ ⊗[ℤ] ℤ) = 1 := by
  rw [(TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).finrank_eq, Module.finrank_self]

private lemma finrank_padic_tensor_padicInt :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] ℤ_[p]) = 1 := by
  rw [(TensorProduct.AlgebraTensorModule.rid ℤ_[p] ℚ_[p] ℚ_[p]).finrank_eq, Module.finrank_self]

/-- Rationalization `(PadicLatticeMap.intPowCast p c).ratHom` is bijective for every
$c \in \mathbb{N}$ (`\label{prop:ground-producer-int-pow}`). -/
theorem boundedCokernel_bijective_ratHom_intPowCast (c : ℕ) :
    Function.Bijective (PadicLatticeMap.intPowCast p c).ratHom := by
  refine boundedCokernel_bijective_padicRatHom_of_finrank_eq p
    (PadicLatticeMap.intPowCast p c).toAddMonoidHom c (boundedCokernel_intPowCast p c) ?_
  rw [finrank_rat_tensor_int, finrank_padic_tensor_padicInt]

/-- Integral cokernel of `(PadicLatticeMap.intPowCast p c).liftHom` is finite of exact cardinality
$p^c$ (`\label{prop:ground-producer-int-pow}`). -/
theorem boundedCokernel_finite_quotient_intPowCast (c : ℕ) :
    Finite (ℤ_[p] ⧸ LinearMap.range (PadicLatticeMap.intPowCast p c).liftHom) ∧
      Nat.card (ℤ_[p] ⧸ LinearMap.range (PadicLatticeMap.intPowCast p c).liftHom) = p ^ c := by
  refine ⟨boundedCokernel_finite_quotient p _ c (boundedCokernel_intPowCast p c), ?_⟩
  have hrange : LinearMap.range (PadicLatticeMap.intPowCast p c).liftHom =
      Ideal.span {(p : ℤ_[p]) ^ c} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.inductionOn with
      | tmul z k =>
        rw [PadicLatticeMap.liftHom_tmul, PadicLatticeMap.intPowCast_apply, smul_eq_mul,
          Ideal.mem_span_singleton]
        exact ⟨z * (k : ℤ_[p]), by ring⟩
      | add u v hu hv =>
        rw [map_add]
        exact Submodule.add_mem _ hu hv
    · rw [Ideal.span_le]
      rintro _ ⟨rfl⟩
      simpa using boundedCokernel_intPowCast p c 1
  rw [hrange, Nat.card_congr (PadicInt.quotientSpanPowEquivZMod (p := p) c).toEquiv, Nat.card_zmod]

/-- At exponent $c = 0$, `(PadicLatticeMap.intPowCast p 0).liftHom` is surjective via Nakayama
(`\label{prop:ground-producer-int-pow}`). -/
theorem padicNakayama_surjective_intPowCast_zero :
    Function.Surjective (PadicLatticeMap.intPowCast p 0).liftHom := by
  refine padicNakayama_surjective_of_forall_exists p _ fun y ↦ ⟨y ⊗ₜ[ℤ] (1 : ℤ), 0, ?_⟩
  simp [PadicLatticeMap.liftHom_tmul, PadicLatticeMap.intPowCast_apply]

/-- Uniform bounded-exponent cokernel property for `PadicLatticeMap.freePiPowCast p r c` with
exponent bound $\sup_i c(i)$ (`\label{prop:ground-producer-free-pi}`). -/
theorem boundedCokernel_freePiPowCast (r : ℕ) (c : Fin r → ℕ) (y : Fin r → ℤ_[p]) :
    ((p : ℤ_[p]) ^ (Finset.univ.sup c)) • y ∈
      LinearMap.range (PadicLatticeMap.freePiPowCast p r c).liftHom := by
  classical
  let C : ℕ := Finset.univ.sup c
  refine ⟨∑ i : Fin r,
      ((y i * (p : ℤ_[p]) ^ (C - c i)) ⊗ₜ[ℤ] Pi.single (M := fun _ : Fin r ↦ ℤ) i (1 : ℤ)), ?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply, PadicLatticeMap.liftHom_tmul, Pi.smul_apply,
    PadicLatticeMap.freePiPowCast_apply, smul_eq_mul]
  have hterm : ∀ i : Fin r,
      (y i * (p : ℤ_[p]) ^ (C - c i)) *
        ((p : ℤ_[p]) ^ c j * (Pi.single (M := fun _ : Fin r ↦ ℤ) i (1 : ℤ) j : ℤ_[p])) =
      if i = j then ((p : ℤ_[p]) ^ C) * y j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Pi.single_eq_same, Int.cast_one, mul_one]
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := c) (Finset.mem_univ i)),
        mul_comm]
    · simp only [hij, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hij), Int.cast_zero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp [C]

/-- Rationalization `(PadicLatticeMap.freePiPowCast p r c).ratHom` is bijective of exact
$\mathbb{Q}_p$-rank $r$ (`\label{prop:ground-producer-free-pi}`). -/
theorem boundedCokernel_bijective_ratHom_freePiPowCast (r : ℕ) (c : Fin r → ℕ) :
    Function.Bijective (PadicLatticeMap.freePiPowCast p r c).ratHom ∧
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] (Fin r → ℤ)) = r := by
  have hrat_dim : Module.finrank ℚ (ℚ ⊗[ℤ] (Fin r → ℤ)) = r := by
    rw [Module.finrank_baseChange, Module.finrank_fin_fun]
  have hmod_dim : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (Fin r → ℤ_[p])) = r := by
    rw [Module.finrank_baseChange, Module.finrank_fin_fun]
  refine ⟨boundedCokernel_bijective_padicRatHom_of_finrank_eq p
    (PadicLatticeMap.freePiPowCast p r c).toAddMonoidHom (Finset.univ.sup c)
    (boundedCokernel_freePiPowCast p r c) (hrat_dim.trans hmod_dim.symm), ?_⟩
  rw [finrank_padic_tensor_eq_finrank_rat_tensor, hrat_dim]

/-- Integral cokernel of `(PadicLatticeMap.freePiPowCast p r c).liftHom` is finite
(`\label{prop:ground-producer-free-pi}`). -/
theorem boundedCokernel_finite_quotient_freePiPowCast (r : ℕ) (c : Fin r → ℕ) :
    Finite ((Fin r → ℤ_[p]) ⧸ LinearMap.range (PadicLatticeMap.freePiPowCast p r c).liftHom) :=
  boundedCokernel_finite_quotient p _ (Finset.univ.sup c) (boundedCokernel_freePiPowCast p r c)

/-- For `[NeZero n]`, $\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ has exact $p$-adic and rational
base-change rank $1$ (`\label{prop:ground-producer-torsion-split}`). -/
theorem padicBaseChange_finrank_int_prod_zmod (n : ℕ) [NeZero n] :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] (ℤ × ZMod n)) = 1 ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] (ℤ × ZMod n)) = 1 := by
  have h1 : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] (ℤ × ZMod n)) = 1 := by
    rw [padicBaseChange_finrank_prod_torsion p ℤ isOfFinAddOrder_of_finite, finrank_rat_tensor_int]
  exact ⟨h1, (finrank_padic_tensor_eq_finrank_rat_tensor p (ℤ × ZMod n)).symm.trans h1⟩

/-- Bounded $p^c$-cokernel witness for `PadicLatticeMap.torsionProdPowCast p n c`
(`\label{prop:ground-producer-torsion-split}`). -/
theorem boundedCokernel_torsionProdPowCast (n c : ℕ) (y : ℤ_[p]) :
    ((p : ℤ_[p]) ^ c) • y ∈ LinearMap.range (PadicLatticeMap.torsionProdPowCast p n c).liftHom := by
  refine ⟨y ⊗ₜ[ℤ] ((1 : ℤ), (0 : ZMod n)), ?_⟩
  rw [PadicLatticeMap.liftHom_tmul, PadicLatticeMap.torsionProdPowCast_apply, Int.cast_one,
    mul_one, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Rationalization `(PadicLatticeMap.torsionProdPowCast p n c).ratHom` is bijective when
`[NeZero n]` (`\label{prop:ground-producer-torsion-split}`). -/
theorem boundedCokernel_bijective_ratHom_torsionProdPowCast (n c : ℕ) [NeZero n] :
    Function.Bijective (PadicLatticeMap.torsionProdPowCast p n c).ratHom := by
  refine boundedCokernel_bijective_padicRatHom_of_finrank_eq p
    (PadicLatticeMap.torsionProdPowCast p n c).toAddMonoidHom c
    (boundedCokernel_torsionProdPowCast p n c) ?_
  rw [(padicBaseChange_finrank_int_prod_zmod p n).2, finrank_padic_tensor_padicInt]

/-- Both integral lift kernel and integral lift cokernel of
`PadicLatticeMap.torsionProdPowCast p n c` are finite
(`\label{prop:ground-producer-torsion-split}`). -/
theorem boundedCokernel_finite_ker_torsionProdPowCast (n c : ℕ) [NeZero n] :
    Finite (LinearMap.ker (PadicLatticeMap.torsionProdPowCast p n c).liftHom) ∧
      Finite (ℤ_[p] ⧸ LinearMap.range (PadicLatticeMap.torsionProdPowCast p n c).liftHom) := by
  refine ⟨boundedCokernel_finite_liftKer_of_finrank_eq p
    (PadicLatticeMap.torsionProdPowCast p n c).toAddMonoidHom c
    (boundedCokernel_torsionProdPowCast p n c) ?_,
    boundedCokernel_finite_quotient p _ c (boundedCokernel_torsionProdPowCast p n c)⟩
  rw [(padicBaseChange_finrank_int_prod_zmod p n).2, finrank_padic_tensor_padicInt]

/-- For `[NeZero n]`, `PadicLatticeMap.bitorsionPowCast p r n c d` has bijective rationalization of
rank $r$, finite integral kernel, and finite integral cokernel
(`\label{prop:ground-producer-torsion-split}`). -/
theorem boundedCokernel_bijective_ratHom_bitorsionPowCast (r n c d : ℕ) [NeZero n] :
    Function.Bijective (PadicLatticeMap.bitorsionPowCast p r n c d).ratHom ∧
      Finite (LinearMap.ker (PadicLatticeMap.bitorsionPowCast p r n c d).liftHom) ∧
      Finite (((Fin r → ℤ_[p]) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d})) ⧸
        LinearMap.range (PadicLatticeMap.bitorsionPowCast p r n c d).liftHom) := by
  classical
  let C : ℕ := max c d
  have hc_bdd : ∀ y : (Fin r → ℤ_[p]) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d}),
      ((p : ℤ_[p]) ^ C) • y ∈
        LinearMap.range (PadicLatticeMap.bitorsionPowCast p r n c d).liftHom := by
    rintro ⟨y₁, y₂⟩
    have hcC : c ≤ C := le_max_left c d
    have hdC : d ≤ C := le_max_right c d
    have hy₂ : ((p : ℤ_[p]) ^ C) • y₂ = 0 := by
      refine Submodule.Quotient.induction_on _ y₂ fun z ↦ ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact ⟨((p : ℤ_[p]) ^ (C - d)) * z, by
        rw [smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hdC]⟩
    refine ⟨∑ i : Fin r,
        ((y₁ i * (p : ℤ_[p]) ^ (C - c)) ⊗ₜ[ℤ]
          (Pi.single (M := fun _ : Fin r ↦ ℤ) i (1 : ℤ), (0 : ZMod n))), ?_⟩
    rw [map_sum]
    refine Prod.ext ?_ ?_
    · funext j
      simp only [Prod.fst_sum, Finset.sum_apply, PadicLatticeMap.liftHom_tmul, Prod.smul_fst,
        Pi.smul_apply, smul_eq_mul]
      have hfst : ∀ i : Fin r,
          ((PadicLatticeMap.bitorsionPowCast p r n c d)
            (Pi.single (M := fun _ : Fin r ↦ ℤ) i (1 : ℤ), (0 : ZMod n))).1 j =
          (p : ℤ_[p]) ^ c * (Pi.single (M := fun _ : Fin r ↦ ℤ) i (1 : ℤ) j : ℤ_[p]) :=
        fun _ ↦ rfl
      simp_rw [hfst]
      have hterm : ∀ i : Fin r,
          (y₁ i * (p : ℤ_[p]) ^ (C - c)) *
            ((p : ℤ_[p]) ^ c * (Pi.single (M := fun _ : Fin r ↦ ℤ) i (1 : ℤ) j : ℤ_[p])) =
          if i = j then ((p : ℤ_[p]) ^ C) * y₁ j else 0 := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Pi.single_eq_same, Int.cast_one, mul_one]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hcC, mul_comm]
        · simp only [hij, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hij), Int.cast_zero, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp [C]
    · simp only [Prod.snd_sum, PadicLatticeMap.liftHom_tmul, Prod.smul_snd]
      change (∑ _i : Fin r, _ • (0 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d})) =
        ((p : ℤ_[p]) ^ C) • y₂
      simp [hy₂]
  have hfinQ : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d}) := by
    have : NeZero (p ^ d) := ⟨pow_ne_zero d (Fact.out : p.Prime).ne_zero⟩
    exact Finite.of_equiv _ (PadicInt.quotientSpanPowEquivZMod (p := p) d).symm.toEquiv
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin r → ℤ) × ZMod n)) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]]
        ((Fin r → ℤ_[p]) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ d}))) := by
    rw [← finrank_padic_tensor_eq_finrank_rat_tensor p,
      padicBaseChange_finrank_prod_torsion p (Fin r → ℤ) isOfFinAddOrder_of_finite,
      Module.finrank_baseChange, Module.finrank_fin_fun,
      (padicBaseChangeModProdEquiv p (Fin r → ℤ_[p]) _).finrank_eq,
      Module.finrank_prod, Module.finrank_baseChange, Module.finrank_fin_fun,
      (boundedCokernel_finite_iff_finrank_zero p _).mp hfinQ, add_zero]
  exact ⟨boundedCokernel_bijective_padicRatHom_of_finrank_eq p _ C hc_bdd hrank,
    boundedCokernel_finite_liftKer_of_finrank_eq p _ C hc_bdd hrank,
    boundedCokernel_finite_quotient p _ C hc_bdd⟩

/-- **Sharpness 1a**: on $M = \mathbb{Q}_p$, scalar multiplication by $p$ is surjective, so
$p \cdot \mathbb{Q}_p = \mathbb{Q}_p$ (`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem padicNakayama_mod_p_top_on_padic :
    Submodule.span ℤ_[p] (Set.range fun m : ℚ_[p] ↦ (p : ℤ_[p]) • m) = ⊤ := by
  rw [eq_top_iff]
  rintro q -
  refine Submodule.subset_span ⟨(p : ℚ_[p])⁻¹ * q, ?_⟩
  dsimp only
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Algebra.smul_def, map_natCast, mul_inv_cancel_left₀ hp0]

/-- **Sharpness 1b (Nakayama fails without `[Module.Finite ℤ_[p] M]`)**:
$0 : \mathrm{PUnit} \to_{\mathbb{Z}_p} \mathbb{Q}_p$ satisfies $\top \le \mathrm{im}(0) \sqcup
p \cdot \mathbb{Q}_p$, yet is not surjective (`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem padicNakayama_not_surjective_without_finite :
    (⊤ : Submodule ℤ_[p] ℚ_[p]) ≤
        LinearMap.range (0 : PUnit.{1} →ₗ[ℤ_[p]] ℚ_[p]) ⊔
          Submodule.span ℤ_[p] (Set.range fun m : ℚ_[p] ↦ (p : ℤ_[p]) • m) ∧
      ¬ Function.Surjective (0 : PUnit.{1} →ₗ[ℤ_[p]] ℚ_[p]) := by
  refine ⟨by rw [padicNakayama_mod_p_top_on_padic p, sup_top_eq], fun hsurj ↦ ?_⟩
  obtain ⟨_, h1⟩ := hsurj (1 : ℚ_[p])
  exact one_ne_zero h1.symm

/-- Corollary: $\mathbb{Q}_p$ is not finitely generated as a $\mathbb{Z}_p$-module
(`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem padicNakayama_not_moduleFinite_padic : ¬ Module.Finite ℤ_[p] ℚ_[p] := by
  intro hFin
  have h := padicNakayama_not_surjective_without_finite p
  exact h.2 (padicNakayama_surjective p (0 : PUnit.{1} →ₗ[ℤ_[p]] ℚ_[p]) h.1)

private lemma pow_one_smul_eq_zero_pi_quot
    (y : ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})) : ((p : ℤ_[p]) ^ 1) • y = 0 := by
  ext n
  rw [Pi.smul_apply, Pi.zero_apply]
  refine Submodule.Quotient.induction_on _ (y n) fun z ↦ ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  exact ⟨z, rfl⟩

private lemma not_finite_pi_quot_span_p :
    ¬ Finite (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})) := by
  intro hFin
  have hp1 : 1 < p ^ 1 := (pow_one p).symm ▸ (Fact.out : p.Prime).one_lt
  have : Nontrivial (ZMod (p ^ 1)) := ZMod.nontrivial_iff.mpr hp1.ne'
  have : Nontrivial (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}) :=
    (PadicInt.quotientSpanPowEquivZMod (p := p) 1).toEquiv.nontrivial
  have : Infinite (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})) := Pi.infinite_of_left
  exact not_finite (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}))

/-- **Sharpness 2a (bounded-exponent cokernel finiteness fails without `[Module.Finite ℤ_[p] M]`)**:
on $M = \mathbb{N} \to (\mathbb{Z}_p / (p))$, $0 : \mathrm{PUnit} \to_{\mathbb{Z}_p} M$ has bounded
$p^1$-cokernel, yet $M / \mathrm{im}(0)$ is infinite
(`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem boundedCokernel_not_finite_quotient_without_finite :
    (∀ y : ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}),
        ((p : ℤ_[p]) ^ 1) • y ∈ LinearMap.range
          (0 : PUnit.{1} →ₗ[ℤ_[p]] (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})))) ∧
      ¬ Finite ((ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})) ⧸ LinearMap.range
          (0 : PUnit.{1} →ₗ[ℤ_[p]] (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})))) := by
  refine ⟨fun y ↦ ?_, fun hFin ↦ ?_⟩
  · rw [pow_one_smul_eq_zero_pi_quot p y]
    exact Submodule.zero_mem _
  · have hinj : Function.Injective (Submodule.Quotient.mk (p := LinearMap.range
        (0 : PUnit.{1} →ₗ[ℤ_[p]] (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}))))) := by
      intro a b hab
      rw [← sub_eq_zero]
      have hsub : Submodule.Quotient.mk (p := LinearMap.range
          (0 : PUnit.{1} →ₗ[ℤ_[p]] (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})))) (a - b) = 0 := by
        rw [Submodule.Quotient.mk_sub, hab, sub_self]
      have hmem := (Submodule.Quotient.mk_eq_zero _).mp hsub
      rwa [LinearMap.range_zero, Submodule.mem_bot] at hmem
    exact not_finite_pi_quot_span_p p (Finite.of_injective _ hinj)

/-- **Sharpness 2b (zero $\mathbb{Q}_p$-rank finiteness fails without `[Module.Finite ℤ_[p] M]`)**:
$M = \mathbb{N} \to (\mathbb{Z}_p / (p))$ satisfies
$\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M) = 0$, yet is infinite
(`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem boundedCokernel_not_finite_of_finrank_zero_without_finite :
    Module.finrank ℚ_[p]
        (ℚ_[p] ⊗[ℤ_[p]] (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}))) = 0 ∧
      ¬ Finite (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})) := by
  have : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] (ℕ → (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}))) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun w ↦ ?_
    induction w using TensorProduct.inductionOn with
    | tmul q y =>
      rw [padic_eq_pow_smul_mul_inv p 1 q, TensorProduct.smul_tmul,
        pow_one_smul_eq_zero_pi_quot p y, TensorProduct.tmul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]
  exact ⟨Module.finrank_eq_zero_of_subsingleton ℚ_[p] _, not_finite_pi_quot_span_p p⟩

/-- **Sharpness 3 (rational surjectivity vs. integral surjectivity for $c \ge 1$)**: when
$1 \le c$, `(PadicLatticeMap.intPowCast p c).ratHom` is surjective over $\mathbb{Q}_p$, whereas
`(PadicLatticeMap.intPowCast p c).liftHom` is not surjective over $\mathbb{Z}_p$
(`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem boundedCokernel_not_surjective_intPowCast_of_pos {c : ℕ} (hc : 1 ≤ c) :
    Function.Surjective (PadicLatticeMap.intPowCast p c).ratHom ∧
      ¬ Function.Surjective (PadicLatticeMap.intPowCast p c).liftHom := by
  refine ⟨(boundedCokernel_bijective_ratHom_intPowCast p c).2, fun hsurj ↦ ?_⟩
  have : Subsingleton (ℤ_[p] ⧸ LinearMap.range (PadicLatticeMap.intPowCast p c).liftHom) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  have hcard1 : Nat.card (ℤ_[p] ⧸ LinearMap.range (PadicLatticeMap.intPowCast p c).liftHom) = 1 :=
    Nat.card_unique
  have hcardp := (boundedCokernel_finite_quotient_intPowCast p c).2
  have hgt : 1 < p ^ c := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hc)
  omega

/-- **Sharpness 4 (Nakayama requires membership in $(p)$)**: replacing $(p)$ by the unit
$1 + p \notin (p)$ allows $0 : \mathrm{PUnit} \to_{\mathbb{Z}_p} \mathbb{Z}_p$ to satisfy
$\top \le \mathrm{im}(0) \sqcup (1 + p) \cdot \mathbb{Z}_p$ while failing to be surjective
(`\label{prop:nakayama-and-finiteness-sharpness}`). -/
theorem padicNakayama_not_surjective_mod_one_add_p :
    (⊤ : Submodule ℤ_[p] ℤ_[p]) ≤
        LinearMap.range (0 : PUnit.{1} →ₗ[ℤ_[p]] ℤ_[p]) ⊔
          Submodule.span ℤ_[p] (Set.range fun m : ℤ_[p] ↦ (1 + (p : ℤ_[p])) • m) ∧
      ¬ Function.Surjective (0 : PUnit.{1} →ₗ[ℤ_[p]] ℤ_[p]) := by
  have hu : IsUnit (1 + (p : ℤ_[p])) := by
    have hmem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _
    have hjac : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
      rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]
    simpa [mul_one, add_comm] using Ring.mem_jacobson_iff.mp hjac 1
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨?_, ?_⟩
  · rintro y -
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨(↑u⁻¹ : ℤ_[p]) * y, ?_⟩)
    dsimp only
    rw [← hu_eq, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
  · intro hsurj
    obtain ⟨_, h1⟩ := hsurj (1 : ℤ_[p])
    exact one_ne_zero h1.symm

end GroundProducersAndSharpness

end

end AlgebraicKTheory
