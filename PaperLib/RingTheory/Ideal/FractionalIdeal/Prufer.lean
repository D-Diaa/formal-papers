module

public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation

import PaperLib.RingTheory.Ideal.FractionalIdeal.Localization

/-!
# Fractional-Ideal Projectivity, Submodule Linearity, and Jensen's Calculus Over Prüfer Domains

Let $R$ be an integral domain with fraction field $K$. Building on the foundational definition and
overring theory of Prüfer domains (`IsPruferDomain` in
`PaperLib.RingTheory.MultiplicativeIdeal.Prufer`), divisorial ($v$-) closure
(`PaperLib.RingTheory.MultiplicativeIdeal.StarOperation`), and unconditional local-global and
Cartan–Eilenberg localization principles (`PaperLib.RingTheory.Ideal.FractionalIdeal.Localization`),
this module develops the homological, valuation-module, divisorial, and fractional-ideal lattice
calculus of Prüfer domains:

1. **Homological, local, and six-way characterizations**: every finitely generated ideal of $R$ and
   every finitely generated fractional ideal $I \in \mathcal{F}(R, K)$ (including $I = 0$) over a
   Prüfer domain is projective as an $R$-module (`PaperLib.IsPruferDomain.projective_of_fg`,
   `PaperLib.FractionalIdeal.projective_of_fg_of_isPruferDomain`), yielding converse projectivity
   criteria (`PaperLib.IsPruferDomain.iff_forall_fg_projective`,
   `PaperLib.IsPruferDomain.iff_forall_fg_fractionalIdeal_projective`), direct prime and maximal
   ideal valuation-stalk characterizations (`PaperLib.IsPruferDomain.of_valuationRing_atMaximal`,
   `PaperLib.IsPruferDomain.iff_forall_isMaximal_valuationRing`), and the unified six-way
   equivalence (`PaperLib.IsPruferDomain.tfae`).
2. **Total ordering over valuation domains**: over any valuation domain $V$ with fraction field $K$,
   the lattice of *all* $V$-submodules of $K$ and hence all fractional ideals
   $\mathcal{F}(V, K)$ is totally ordered under inclusion
   (`PaperLib.ValuationRing.submodule_le_total`, `PaperLib.ValuationRing.fractionalIdeal_le_total`).
3. **Divisoriality, cancellation, and Jensen's unconditional fractional-ideal laws**: over a Prüfer
   domain $R$, every finitely generated fractional ideal $I \in \mathcal{F}(R, K)$ is divisorial
   (`PaperLib.FractionalIdeal.isDivisorial_of_fg`,
   `PaperLib.FractionalIdeal.vClosure_eq_self_of_fg`), every nonzero finitely generated fractional
   ideal satisfies $I I^{-1} = 1$ and cancels on inclusions and products
   (`PaperLib.FractionalIdeal.mul_inv_cancel_of_fg`,
   `PaperLib.FractionalIdeal.mul_le_mul_iff_left_of_fg`,
   `PaperLib.FractionalIdeal.mul_le_mul_iff_right_of_fg`,
   `PaperLib.FractionalIdeal.mul_left_cancel_of_fg`,
   `PaperLib.FractionalIdeal.mul_right_cancel_of_fg`,
   `PaperLib.FractionalIdeal.mul_left_inj_of_fg`,
   `PaperLib.FractionalIdeal.mul_right_inj_of_fg`), and *all* fractional ideals
   $I, J, L \in \mathcal{F}(R, K)$ satisfy Jensen's five unconditional distributivity and
   product-intersection laws
   (`PaperLib.FractionalIdeal.inf_add_distrib_of_isPruferDomain`,
   `PaperLib.FractionalIdeal.add_inf_distrib_of_isPruferDomain`,
   `PaperLib.IsPruferDomain.distribLatticeFractionalIdeal`,
   `PaperLib.FractionalIdeal.add_mul_inf_eq_mul_of_isPruferDomain`,
   `PaperLib.FractionalIdeal.mul_inf_distrib_of_isPruferDomain`,
   `PaperLib.FractionalIdeal.inf_mul_distrib_of_isPruferDomain`), together with
   $1 \le (I / J) + (J / I)$ for nonzero finitely generated fractional ideals
   (`PaperLib.FractionalIdeal.one_le_div_add_div_of_fg`), converse fractional-ideal
   characterizations (`PaperLib.isPruferDomain_iff_fractionalIdeal_inf_add_distrib`,
   `PaperLib.isPruferDomain_iff_fractionalIdeal_add_mul_inf_eq_mul`), and concrete positive and
   negative witnesses on $\mathbb{Z}$ and $\mathbb{Q}[X_0, X_1]$ (`PaperLib.isPruferDomain_int`,
   `PaperLib.not_isPruferDomain_mvPolynomial_fin_two_rat`).

## Main declarations

- `PaperLib.IsPruferDomain.projective_of_fg`,
  `PaperLib.FractionalIdeal.projective_of_fg_of_isPruferDomain`,
  `PaperLib.IsPruferDomain.iff_forall_fg_projective`,
  `PaperLib.IsPruferDomain.iff_forall_fg_fractionalIdeal_projective`: projectivity of finitely
  generated integral and fractional ideals as a characterization of Prüfer domains.
- `PaperLib.IsPruferDomain.of_valuationRing_atMaximal`,
  `PaperLib.IsPruferDomain.iff_forall_isMaximal_valuationRing`, `PaperLib.IsPruferDomain.tfae`:
  direct prime/maximal valuation-localization criteria and the six-way equivalence for Prüfer
  domains.
- `PaperLib.ValuationRing.submodule_le_total`, `PaperLib.ValuationRing.fractionalIdeal_le_total`:
  total inclusion order on $V$-submodules of $K$ and fractional ideals $\mathcal{F}(V, K)$ over a
  valuation domain.
- `PaperLib.FractionalIdeal.mul_inv_cancel_of_fg`, `PaperLib.FractionalIdeal.isDivisorial_of_fg`,
  `PaperLib.FractionalIdeal.vClosure_eq_self_of_fg`,
  `PaperLib.FractionalIdeal.mul_le_mul_iff_left_of_fg`,
  `PaperLib.FractionalIdeal.mul_le_mul_iff_right_of_fg`,
  `PaperLib.FractionalIdeal.mul_left_cancel_of_fg`,
  `PaperLib.FractionalIdeal.mul_right_cancel_of_fg`, `PaperLib.FractionalIdeal.mul_left_inj_of_fg`,
  `PaperLib.FractionalIdeal.mul_right_inj_of_fg`: inverse cancellation, divisoriality, and
  multiplicative cancellation of finitely generated fractional ideals over a Prüfer domain.
- `PaperLib.FractionalIdeal.inf_add_distrib_of_isPruferDomain`,
  `PaperLib.FractionalIdeal.add_inf_distrib_of_isPruferDomain`,
  `PaperLib.IsPruferDomain.distribLatticeFractionalIdeal`,
  `PaperLib.FractionalIdeal.add_mul_inf_eq_mul_of_isPruferDomain`,
  `PaperLib.FractionalIdeal.mul_inf_distrib_of_isPruferDomain`,
  `PaperLib.FractionalIdeal.inf_mul_distrib_of_isPruferDomain`,
  `PaperLib.FractionalIdeal.one_le_div_add_div_of_fg`,
  `PaperLib.isPruferDomain_iff_fractionalIdeal_inf_add_distrib`,
  `PaperLib.isPruferDomain_iff_fractionalIdeal_add_mul_inf_eq_mul`: Jensen's unconditional
  fractional-ideal identities, explicit distributive lattice structure on $\mathcal{F}(R, K)$,
  quotient comaximality, and converse Prüfer characterizations.
- `PaperLib.isPruferDomain_int`, `PaperLib.not_isPruferDomain_mvPolynomial_fin_two_rat`: nontrivial
  positive and negative witnesses on $\mathbb{Z}$ and $\mathbb{Q}[X_0, X_1]$.
-/

public section

open scoped nonZeroDivisors

namespace PaperLib

/-! ### Homological, Local, and Six-Way Characterizations of Prüfer Domains -/

section Characterizations

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Every finitely generated ideal of a Prüfer domain $R$ is projective as an $R$-module. -/
theorem IsPruferDomain.projective_of_fg [_root_.IsPruferDomain R] {I : Ideal R} (hfg : I.FG) :
    Module.Projective R I := by
  by_cases hI0 : I = ⊥
  · subst hI0
    infer_instance
  · exact ((Ideal.isUnit_coeIdeal_iff_projective (FractionRing R)).mp
      (_root_.IsPruferDomain.isUnit_coeIdeal hfg hI0)).2

/-- Over a Prüfer domain $R$, every finitely generated fractional ideal $I \in \mathcal{F}(R, K)$
(including $I = 0$) is projective as an $R$-module. -/
theorem FractionalIdeal.projective_of_fg_of_isPruferDomain [_root_.IsPruferDomain R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] {I : FractionalIdeal R⁰ K}
    (hfg : (I : Submodule R K).FG) : Module.Projective R I := by
  by_cases hI0 : I = 0
  · subst hI0
    exact Module.Projective.of_equiv (LinearEquiv.ofEq (⊥ : Submodule R K)
      ((0 : FractionalIdeal R⁰ K) : Submodule R K)
      _root_.FractionalIdeal.coeToSubmodule_zero.symm)
  · exact (FractionalIdeal.isUnit_iff_projective.mp
      (_root_.IsPruferDomain.isUnit_fractionalIdeal hfg hI0)).2

/-- Homological characterization of Prüfer domains: an integral domain $R$ is a Prüfer domain if
and only if every finitely generated ideal of $R$ is a projective $R$-module. -/
theorem IsPruferDomain.iff_forall_fg_projective :
    _root_.IsPruferDomain R ↔ ∀ I : Ideal R, I.FG → Module.Projective R I :=
  ⟨fun _ _ hfg ↦ IsPruferDomain.projective_of_fg hfg, fun h ↦
    (isPruferDomain_iff (FractionRing R)).mpr fun I hfg hI0 ↦
      (Ideal.isUnit_coeIdeal_iff_projective (FractionRing R)).mpr ⟨hI0, h I hfg⟩⟩

/-- Fractional-ideal homological characterization of Prüfer domains: an integral domain $R$ with
fraction field $K$ is a Prüfer domain if and only if every finitely generated fractional ideal
$I \in \mathcal{F}(R, K)$ is projective as an $R$-module. -/
theorem IsPruferDomain.iff_forall_fg_fractionalIdeal_projective (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    _root_.IsPruferDomain R ↔
      ∀ I : FractionalIdeal R⁰ K, (I : Submodule R K).FG → Module.Projective R I :=
  ⟨fun _ _ hfg ↦ FractionalIdeal.projective_of_fg_of_isPruferDomain hfg, fun h ↦
    (isPruferDomain_iff_forall_fg_fractionalIdeal K).mpr fun I hfg hI0 ↦
      FractionalIdeal.isUnit_iff_projective.mpr ⟨hI0, h I hfg⟩⟩

/-- If every maximal localization `Localization.AtPrime M` of an integral domain $R$ is a valuation
domain, then $R$ is a Prüfer domain. -/
theorem IsPruferDomain.of_valuationRing_atMaximal
    (h : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) :
    _root_.IsPruferDomain R := by
  refine (isPruferDomain_iff_forall_fg_fractionalIdeal (FractionRing R)).mpr fun I hfg hI0 ↦ ?_
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hfg
  have hnum_fg : I.num.FG :=
    Module.Finite.iff_fg.mp (Module.Finite.equiv I.equivNumOfIsLocalization)
  refine FractionalIdeal.isUnit_of_fg_of_forall_isMaximal_isPrincipal hI0 hfg fun M _ ↦ ?_
  have : ValuationRing (Localization.AtPrime M) := h M
  exact (FractionalIdeal.isPrincipal_localizedAtPrimeHom_iff_num_map M I).mpr
    (IsBezout.isPrincipal_of_FG _ (hnum_fg.map _))

/-- Local characterization across the maximal spectrum: an integral domain $R$ is a Prüfer domain if
and only if `Localization.AtPrime M` is a valuation domain for every maximal ideal $M$ of $R$. -/
theorem IsPruferDomain.iff_forall_isMaximal_valuationRing :
    _root_.IsPruferDomain R ↔
      ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M) :=
  ⟨fun _ M _ ↦ _root_.IsPruferDomain.valuationRing_atPrime M,
    IsPruferDomain.of_valuationRing_atMaximal⟩

/-- **Six-way characterization of Prüfer domains**: for an integral domain $R$ with fraction field
$K$, the following six conditions are equivalent:
1. `IsPruferDomain R`;
2. every nonzero finitely generated fractional ideal `I : FractionalIdeal R⁰ K` is a unit;
3. every nonzero $2$-generated ideal `Ideal.span {a, b}` of `R` is a unit in
   `FractionalIdeal R⁰ K`;
4. every finitely generated ideal `I : Ideal R` is projective over `R`;
5. `Localization.AtPrime P` is a `ValuationRing` for every prime ideal `P` of `R`;
6. `Localization.AtPrime M` is a `ValuationRing` for every maximal ideal `M` of `R`. -/
theorem IsPruferDomain.tfae (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    List.TFAE
      [_root_.IsPruferDomain R,
       ∀ ⦃I : FractionalIdeal R⁰ K⦄, I ≠ 0 → (I : Submodule R K).FG → IsUnit I,
       ∀ a b : R, (a ≠ 0 ∨ b ≠ 0) → IsUnit ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ K),
       ∀ I : Ideal R, I.FG → Module.Projective R I,
       ∀ (P : Ideal R) [P.IsPrime], ValuationRing (Localization.AtPrime P),
       ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)] := by
  tfae_have 1 ↔ 2 :=
    (isPruferDomain_iff_forall_fg_fractionalIdeal K).trans
      ⟨fun h _ h0 hfg ↦ h hfg h0, fun h _ hfg h0 ↦ h h0 hfg⟩
  tfae_have 1 ↔ 3 := isPruferDomain_iff_span_pair_isUnit K
  tfae_have 1 ↔ 4 := IsPruferDomain.iff_forall_fg_projective
  tfae_have 1 ↔ 5 := isPruferDomain_iff_forall_prime_valuationRing
  tfae_have 1 ↔ 6 := IsPruferDomain.iff_forall_isMaximal_valuationRing
  tfae_finish

end Characterizations

/-! ### Total Inclusion Order Over Valuation Domains -/

namespace ValuationRing

open _root_.ValuationRing

/-- Over a valuation domain $V$ with fraction field $K$, the lattice of all $V$-submodules of $K$
is totally ordered by inclusion. -/
theorem submodule_le_total {V K : Type*} [CommRing V] [IsDomain V] [_root_.ValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] (A B : Submodule V K) : A ≤ B ∨ B ≤ A := by
  by_contra! h
  obtain ⟨hAB, hBA⟩ := h
  obtain ⟨a, haA, haB⟩ : ∃ a ∈ A, a ∉ B := Set.not_subset.mp hAB
  obtain ⟨b, hbB, hbA⟩ : ∃ b ∈ B, b ∉ A := Set.not_subset.mp hBA
  have ha0 : a ≠ 0 := fun h0 ↦ haB (h0 ▸ B.zero_mem)
  have hb0 : b ≠ 0 := fun h0 ↦ hbA (h0 ▸ A.zero_mem)
  rcases isInteger_or_isInteger V (a / b) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrb : r • b = a := by
      rw [Algebra.smul_def, hr, div_mul_cancel₀ _ hb0]
    exact haB (hrb ▸ B.smul_mem r hbB)
  · rw [inv_div] at hr
    have hra : r • a = b := by
      rw [Algebra.smul_def, hr, div_mul_cancel₀ _ ha0]
    exact hbA (hra ▸ A.smul_mem r haA)

/-- Over a valuation domain $V$ with fraction field $K$, the lattice of all fractional ideals
`FractionalIdeal V⁰ K` is totally ordered by inclusion. -/
theorem fractionalIdeal_le_total {V K : Type*} [CommRing V] [IsDomain V] [_root_.ValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] (I J : FractionalIdeal V⁰ K) :
    I ≤ J ∨ J ≤ I :=
  submodule_le_total (I : Submodule V K) (J : Submodule V K)

end ValuationRing

/-! ### Divisoriality, Cancellation, and Jensen's Fractional-Ideal Laws -/

namespace FractionalIdeal

open _root_.FractionalIdeal

section PruferCalculus

variable {R : Type*} [CommRing R] [IsDomain R] [_root_.IsPruferDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a Prüfer domain $R$, every nonzero finitely generated fractional ideal $I$ in $K$ satisfies
$I \cdot I^{-1} = 1$. -/
theorem mul_inv_cancel_of_fg {I : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) : I * I⁻¹ = 1 :=
  (mul_inv_cancel_iff_isUnit K).mpr (_root_.IsPruferDomain.isUnit_fractionalIdeal hfg hI0)

/-- Over a Prüfer domain $R$, every finitely generated fractional ideal $I$ in $K$ (including $0$)
is divisorial (`I.IsDivisorial`). -/
theorem isDivisorial_of_fg {I : FractionalIdeal R⁰ K} (hfg : (I : Submodule R K).FG) :
    I.IsDivisorial := by
  by_cases hI0 : I = 0
  · rw [hI0]
    exact isDivisorial_zero
  · exact (_root_.IsPruferDomain.isUnit_fractionalIdeal hfg hI0).isDivisorial

/-- Over a Prüfer domain $R$, every finitely generated fractional ideal $I$ in $K$ is fixed by the
divisorial closure `vClosure R K`. -/
theorem vClosure_eq_self_of_fg {I : FractionalIdeal R⁰ K} (hfg : (I : Submodule R K).FG) :
    vClosure R K I = I :=
  isDivisorial_iff_vClosure_eq.mp (isDivisorial_of_fg hfg)

/-- Left inclusion cancellation for nonzero finitely generated fractional ideals over a Prüfer
domain: $I J_1 \le I J_2 \iff J_1 \le J_2$. -/
theorem mul_le_mul_iff_left_of_fg {I J₁ J₂ : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) : I * J₁ ≤ I * J₂ ↔ J₁ ≤ J₂ := by
  have hinv : I⁻¹ * I = 1 := by rw [mul_comm, mul_inv_cancel_of_fg hI0 hfg]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_right h I⟩
  calc
    J₁ = (I⁻¹ * I) * J₁ := by rw [hinv, one_mul]
    _ = I⁻¹ * (I * J₁) := mul_assoc _ _ _
    _ ≤ I⁻¹ * (I * J₂) := mul_le_mul_right h I⁻¹
    _ = (I⁻¹ * I) * J₂ := (mul_assoc _ _ _).symm
    _ = J₂ := by rw [hinv, one_mul]

/-- Right inclusion cancellation for nonzero finitely generated fractional ideals over a Prüfer
domain: $J_1 I \le J_2 I \iff J_1 \le J_2$. -/
theorem mul_le_mul_iff_right_of_fg {I J₁ J₂ : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) : J₁ * I ≤ J₂ * I ↔ J₁ ≤ J₂ := by
  rw [mul_comm J₁ I, mul_comm J₂ I, mul_le_mul_iff_left_of_fg hI0 hfg]

/-- Left multiplicative cancellation for nonzero finitely generated fractional ideals over a Prüfer
domain. -/
theorem mul_left_cancel_of_fg {I J₁ J₂ : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) (h : I * J₁ = I * J₂) : J₁ = J₂ :=
  le_antisymm ((mul_le_mul_iff_left_of_fg hI0 hfg).mp h.le)
    ((mul_le_mul_iff_left_of_fg hI0 hfg).mp h.ge)

/-- Right multiplicative cancellation for nonzero finitely generated fractional ideals over a Prüfer
domain. -/
theorem mul_right_cancel_of_fg {I J₁ J₂ : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) (h : J₁ * I = J₂ * I) : J₁ = J₂ :=
  le_antisymm ((mul_le_mul_iff_right_of_fg hI0 hfg).mp h.le)
    ((mul_le_mul_iff_right_of_fg hI0 hfg).mp h.ge)

/-- Left multiplicative injectivity equivalence for nonzero finitely generated fractional ideals
over a Prüfer domain: $I J_1 = I J_2 \iff J_1 = J_2$. -/
theorem mul_left_inj_of_fg {I J₁ J₂ : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) : I * J₁ = I * J₂ ↔ J₁ = J₂ :=
  ⟨mul_left_cancel_of_fg hI0 hfg, fun h ↦ congrArg (I * ·) h⟩

/-- Right multiplicative injectivity equivalence for nonzero finitely generated fractional ideals
over a Prüfer domain: $J_1 I = J_2 I \iff J_1 = J_2$. -/
theorem mul_right_inj_of_fg {I J₁ J₂ : FractionalIdeal R⁰ K} (hI0 : I ≠ 0)
    (hfg : (I : Submodule R K).FG) : J₁ * I = J₂ * I ↔ J₁ = J₂ :=
  ⟨mul_right_cancel_of_fg hI0 hfg, fun h ↦ congrArg (· * I) h⟩

private lemma localizedAtPrime_le_total (P : Ideal R) [P.IsPrime]
    (A B : FractionalIdeal
      (Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors)⁰ K) :
    A ≤ B ∨ B ≤ A := by
  let Rp := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : ValuationRing (Localization.AtPrime P) := _root_.IsPruferDomain.valuationRing_atPrime P
  let e : Localization.AtPrime P ≃ₐ[R] Rp :=
    IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) Rp
  have : ValuationRing Rp := Function.Surjective.valuationRing e.toRingHom e.surjective
  exact PaperLib.ValuationRing.fractionalIdeal_le_total A B

/-- **Jensen's intersection-over-sum distributivity law**: over a Prüfer domain $R$, binary
intersection distributes over addition unconditionally for all fractional ideals
$I, J, L \in \mathcal{F}(R, K)$. -/
theorem inf_add_distrib_of_isPruferDomain (I J L : FractionalIdeal R⁰ K) :
    I ⊓ (J + L) = (I ⊓ J) + (I ⊓ L) := by
  rw [eq_iff_forall_isMaximal]
  intro M _
  simp only [localizedAtPrimeHom_inf, map_add]
  simp only [← sup_eq_add]
  rcases localizedAtPrime_le_total M (localizedAtPrimeHom K M J) (localizedAtPrimeHom K M L) with
    hBC | hCB
  · rw [sup_eq_right.mpr hBC, sup_eq_right.mpr (inf_le_inf_left _ hBC)]
  · rw [sup_eq_left.mpr hCB, sup_eq_left.mpr (inf_le_inf_left _ hCB)]

end PruferCalculus

end FractionalIdeal

namespace IsPruferDomain

/-- The lattice of fractional ideals `FractionalIdeal R⁰ K` over a Prüfer domain $R$ in a fraction
field $K$ forms a distributive lattice (`DistribLattice`). Defined explicitly via
`DistribLattice.ofInfSupLe` rather than as a global instance to avoid lattice diamonds. -/
@[expose, instance_reducible]
def distribLatticeFractionalIdeal {R : Type*} [CommRing R] [IsDomain R] [_root_.IsPruferDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] :
    DistribLattice (FractionalIdeal R⁰ K) :=
  DistribLattice.ofInfSupLe fun I J L ↦ by
    simpa only [_root_.FractionalIdeal.sup_eq_add] using
      (FractionalIdeal.inf_add_distrib_of_isPruferDomain I J L).le

end IsPruferDomain

namespace FractionalIdeal

open _root_.FractionalIdeal

section PruferCalculus

variable {R : Type*} [CommRing R] [IsDomain R] [_root_.IsPruferDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Jensen's sum-over-intersection distributivity law**: over a Prüfer domain $R$, addition
distributes over binary intersection unconditionally for all fractional ideals
$I, J, L \in \mathcal{F}(R, K)$. -/
theorem add_inf_distrib_of_isPruferDomain (I J L : FractionalIdeal R⁰ K) :
    I + (J ⊓ L) = (I + J) ⊓ (I + L) := by
  let _ : DistribLattice (FractionalIdeal R⁰ K) := IsPruferDomain.distribLatticeFractionalIdeal
  simpa only [sup_eq_add] using sup_inf_left I J L

/-- **Jensen's sum-intersection product identity**: over a Prüfer domain $R$,
$(I + J)(I \sqcap J) = I J$ holds unconditionally for all fractional ideals
$I, J \in \mathcal{F}(R, K)$. -/
theorem add_mul_inf_eq_mul_of_isPruferDomain (I J : FractionalIdeal R⁰ K) :
    (I + J) * (I ⊓ J) = I * J := by
  rw [eq_iff_forall_isMaximal]
  intro M _
  simp only [map_mul, map_add, localizedAtPrimeHom_inf]
  simp only [← sup_eq_add]
  rcases localizedAtPrime_le_total M (localizedAtPrimeHom K M I) (localizedAtPrimeHom K M J) with
    hAB | hBA
  · rw [sup_eq_right.mpr hAB, inf_eq_left.mpr hAB, mul_comm]
  · rw [sup_eq_left.mpr hBA, inf_eq_right.mpr hBA]

/-- **Jensen's left multiplication-over-intersection distributivity law**: over a Prüfer domain $R$,
$I (J \sqcap L) = (I J) \sqcap (I L)$ holds unconditionally for all fractional ideals
$I, J, L \in \mathcal{F}(R, K)$. -/
theorem mul_inf_distrib_of_isPruferDomain (I J L : FractionalIdeal R⁰ K) :
    I * (J ⊓ L) = (I * J) ⊓ (I * L) := by
  rw [eq_iff_forall_isMaximal]
  intro M _
  simp only [RingHom.map_mul, localizedAtPrimeHom_inf]
  rcases localizedAtPrime_le_total M (localizedAtPrimeHom K M J) (localizedAtPrimeHom K M L) with
    hBC | hCB
  · rw [inf_eq_left.mpr hBC, inf_eq_left.mpr (mul_le_mul_right hBC _)]
  · rw [inf_eq_right.mpr hCB, inf_eq_right.mpr (mul_le_mul_right hCB _)]

/-- **Jensen's right multiplication-over-intersection distributivity law**: over a Prüfer domain
$R$, $(I \sqcap J) L = (I L) \sqcap (J L)$ holds unconditionally for all fractional ideals
$I, J, L \in \mathcal{F}(R, K)$. -/
theorem inf_mul_distrib_of_isPruferDomain (I J L : FractionalIdeal R⁰ K) :
    (I ⊓ J) * L = (I * L) ⊓ (J * L) := by
  rw [mul_comm, mul_inf_distrib_of_isPruferDomain, mul_comm L I, mul_comm L J]

/-- Over a Prüfer domain $R$, any two nonzero finitely generated fractional ideals
$I, J \in \mathcal{F}(R, K)$ satisfy $1 \le (I / J) + (J / I)$. -/
theorem one_le_div_add_div_of_fg {I J : FractionalIdeal R⁰ K} (hI0 : I ≠ 0) (hJ0 : J ≠ 0)
    (hIfg : (I : Submodule R K).FG) (hJfg : (J : Submodule R K).FG) :
    (1 : FractionalIdeal R⁰ K) ≤ (I / J) + (J / I) := by
  rw [le_iff_forall_isMaximal]
  intro M _
  rw [map_one, map_add, localizedAtPrimeHom_div_of_fg M I hJfg,
    localizedAtPrimeHom_div_of_fg M J hIfg]
  set A := localizedAtPrimeHom K M I
  set B := localizedAtPrimeHom K M J
  have hA0 : A ≠ 0 := (localizedAtPrimeHom_eq_zero_iff M).not.mpr hI0
  have hB0 : B ≠ 0 := (localizedAtPrimeHom_eq_zero_iff M).not.mpr hJ0
  rcases localizedAtPrime_le_total M B A with hBA | hAB
  · exact le_trans ((le_div_iff_mul_le hB0).mpr (by simpa using hBA)) le_self_add
  · exact le_trans ((le_div_iff_mul_le hA0).mpr (by simpa using hAB)) le_add_self

end PruferCalculus

end FractionalIdeal

/-! ### Converse Fractional-Ideal Jensen Characterizations and Separation Witnesses -/

section JensenConverses

open _root_.FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma isPruferDomain_of_spanSingleton_add_mul_inf {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K]
    (h : ∀ a b : R,
      (spanSingleton R⁰ (algebraMap R K a) +
          spanSingleton R⁰ (algebraMap R K b)) *
        (spanSingleton R⁰ (algebraMap R K a) ⊓
          spanSingleton R⁰ (algebraMap R K b)) =
          spanSingleton R⁰ (algebraMap R K a) *
            spanSingleton R⁰ (algebraMap R K b)) :
    _root_.IsPruferDomain R := by
  rw [isPruferDomain_iff_span_pair_isUnit K]
  intro a b hab
  have hcoeq : (Ideal.span ({a, b} : Set R) : FractionalIdeal R⁰ K) =
      spanSingleton R⁰ (algebraMap R K a) +
        spanSingleton R⁰ (algebraMap R K b) := by
    rw [Ideal.span_insert, coeIdeal_sup, coeIdeal_span_singleton, coeIdeal_span_singleton]
  rw [hcoeq]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    have hbK : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb
    rw [ha, map_zero, map_zero, zero_add]
    exact (Units.mk0 _ hbK).isUnit.map (spanSingleton R⁰)
  · by_cases hb : b = 0
    · have haK : algebraMap R K a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
      rw [hb, map_zero, map_zero, add_zero]
      exact (Units.mk0 _ haK).isUnit.map (spanSingleton R⁰)
    · have habK : algebraMap R K a * algebraMap R K b ≠ 0 :=
        mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha)
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb)
      have hprod : IsUnit
          (spanSingleton R⁰ (algebraMap R K a) *
            spanSingleton R⁰ (algebraMap R K b)) := by
        rw [← map_mul (spanSingleton R⁰)]
        exact (Units.mk0 _ habK).isUnit.map (spanSingleton R⁰)
      rw [← h a b] at hprod
      exact (IsUnit.mul_iff.mp hprod).1

/-- **Fractional-ideal sum-intersection product characterization of Prüfer domains**: an integral
domain $R$ with fraction field $K$ is a Prüfer domain if and only if $(I + J)(I \sqcap J) = I J$
for all fractional ideals $I, J \in \mathcal{F}(R, K)$. -/
theorem isPruferDomain_iff_fractionalIdeal_add_mul_inf_eq_mul (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    _root_.IsPruferDomain R ↔ ∀ I J : FractionalIdeal R⁰ K, (I + J) * (I ⊓ J) = I * J :=
  ⟨fun _ ↦ FractionalIdeal.add_mul_inf_eq_mul_of_isPruferDomain,
    fun h ↦ isPruferDomain_of_spanSingleton_add_mul_inf fun _ _ ↦ h _ _⟩

/-- **Fractional-ideal lattice distributivity characterization of Prüfer domains**: an integral
domain $R$ with fraction field $K$ is a Prüfer domain if and only if
$I \sqcap (J + L) = (I \sqcap J) + (I \sqcap L)$ for all fractional ideals
$I, J, L \in \mathcal{F}(R, K)$. -/
theorem isPruferDomain_iff_fractionalIdeal_inf_add_distrib (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    _root_.IsPruferDomain R ↔
      ∀ I J L : FractionalIdeal R⁰ K, I ⊓ (J + L) = (I ⊓ J) + (I ⊓ L) := by
  refine ⟨fun _ ↦ FractionalIdeal.inf_add_distrib_of_isPruferDomain,
    fun h ↦ isPruferDomain_of_spanSingleton_add_mul_inf (K := K) fun a b ↦ ?_⟩
  set A : FractionalIdeal R⁰ K := spanSingleton R⁰ (algebraMap R K a)
  set B : FractionalIdeal R⁰ K := spanSingleton R⁰ (algebraMap R K b)
  refine le_antisymm ?_ ?_
  · rw [add_mul, ← sup_eq_add]
    exact sup_le (mul_le_mul_right inf_le_right A)
      ((mul_le_mul_right inf_le_left B).trans_eq (mul_comm B A))
  · rw [← map_mul (spanSingleton R⁰), spanSingleton_le_iff_mem]
    have ha_AB : algebraMap R K a ∈ A + B :=
      (le_self_add : A ≤ A + B) (mem_spanSingleton_self R⁰ _)
    have hb_AB : algebraMap R K b ∈ A + B :=
      (le_add_self : B ≤ A + B) (mem_spanSingleton_self R⁰ _)
    by_cases hab : a + b = 0
    · have hb_eq : algebraMap R K b = (-1 : R) • algebraMap R K a := by
        rw [eq_neg_of_add_eq_zero_right hab, Algebra.smul_def, map_neg, map_neg, map_one,
          neg_one_mul]
      have hb_inf : algebraMap R K b ∈ A ⊓ B :=
        ⟨(mem_spanSingleton R⁰).mpr ⟨-1, hb_eq.symm⟩, mem_spanSingleton_self R⁰ _⟩
      exact mul_mem_mul ha_AB hb_inf
    · set C : FractionalIdeal R⁰ K := spanSingleton R⁰ (algebraMap R K (a + b))
      have hmem : algebraMap R K (a + b) ∈ C ⊓ (A + B) := by
        refine ⟨mem_spanSingleton_self R⁰ _, ?_⟩
        rw [map_add]
        exact (A + B).coeToSubmodule.add_mem ha_AB hb_AB
      rw [h C A B] at hmem
      obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := (mem_add _ _ _).mp hmem
      obtain ⟨r, hr⟩ := (mem_spanSingleton R⁰).mp hx₁.1
      obtain ⟨s, hs⟩ := (mem_spanSingleton R⁰).mp hx₂.1
      have hrs_mul : (r + s) * (a + b) = 1 * (a + b) := by
        apply IsFractionRing.injective R K
        have hr' : algebraMap R K r * algebraMap R K (a + b) = x₁ := by
          simpa [Algebra.smul_def] using hr
        have hs' : algebraMap R K s * algebraMap R K (a + b) = x₂ := by
          simpa [Algebra.smul_def] using hs
        rw [map_mul, map_add, add_mul, hr', hs', hx₁₂, map_mul, map_one, one_mul]
      have hrs : r + s = 1 := mul_right_cancel₀ hab hrs_mul
      have hrb_A : algebraMap R K (r * b) ∈ A := by
        have heq : algebraMap R K (r * b) = x₁ - r • algebraMap R K a := by
          rw [← hr, Algebra.smul_def, Algebra.smul_def, map_add, map_mul]
          ring
        rw [heq]
        exact (A : Submodule R K).sub_mem hx₁.2
          ((A : Submodule R K).smul_mem r (mem_spanSingleton_self R⁰ _))
      have hrb_inf : algebraMap R K (r * b) ∈ A ⊓ B :=
        ⟨hrb_A, (mem_spanSingleton R⁰).mpr ⟨r, by rw [Algebra.smul_def, map_mul]⟩⟩
      have hsa_B : algebraMap R K (s * a) ∈ B := by
        have heq : algebraMap R K (s * a) = x₂ - s • algebraMap R K b := by
          rw [← hs, Algebra.smul_def, Algebra.smul_def, map_add, map_mul]
          ring
        rw [heq]
        exact (B : Submodule R K).sub_mem hx₂.2
          ((B : Submodule R K).smul_mem s (mem_spanSingleton_self R⁰ _))
      have hsa_inf : algebraMap R K (s * a) ∈ A ⊓ B :=
        ⟨(mem_spanSingleton R⁰).mpr ⟨s, by rw [Algebra.smul_def, map_mul]⟩, hsa_B⟩
      have hab_eq : algebraMap R K a * algebraMap R K b =
          algebraMap R K a * algebraMap R K (r * b) +
            algebraMap R K b * algebraMap R K (s * a) := by
        simp only [← map_mul, ← map_add]
        congr 1
        linear_combination -a * b * hrs
      rw [hab_eq]
      exact ((A + B) * (A ⊓ B)).coeToSubmodule.add_mem
        (mul_mem_mul ha_AB hrb_inf)
        (mul_mem_mul hb_AB hsa_inf)

end JensenConverses

section Witnesses

/-- Positive witness: the ring of integers $\mathbb{Z}$ is a Prüfer domain. -/
theorem isPruferDomain_int : _root_.IsPruferDomain ℤ :=
  inferInstance

/-- Negative witness: the bivariate polynomial ring $\mathbb{Q}[X_0, X_1]$ is not a Prüfer domain,
since its nonzero finitely generated maximal ideal $(X_0, X_1)$ is not projective over
$\mathbb{Q}[X_0, X_1]$. -/
theorem not_isPruferDomain_mvPolynomial_fin_two_rat :
    ¬ _root_.IsPruferDomain (MvPolynomial (Fin 2) ℚ) := fun _ ↦
  let ⟨_, hfg, hnotproj⟩ := Ideal.not_projective_span_X_zero_X_one
  hnotproj (IsPruferDomain.projective_of_fg hfg)

end Witnesses

end PaperLib
