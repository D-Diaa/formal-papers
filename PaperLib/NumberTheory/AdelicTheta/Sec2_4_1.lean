module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_1.RatSAdele
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.NumberTheory.AdelicTheta.Sec2_4_1.LatticeDecay
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure

/-!
# Adelic Theta Functions over $\mathbb{Q}$ and Logarithmic Bounds Near Zero

This module formalizes the rational $S$-local adelic theta function $\Phi_{\mathbb{Q}, S}(f)$,
its $\omega$-isotypic components $\Phi_{\mathbb{Q}, S, \omega}(f)$ for continuous characters
$\omega$ of the compact norm-one $S$-local idele class group $J_{\mathbb{Q}, S}^1$, and their
logarithmic upper bounds as the $S$-local idelic norm tends to $0^+$.

For a finite set $S_f$ of finite places of $\mathbb{Q}$ (representing $S = \{\infty\} \cup S_f$,
so $|S| - 1 = |S_f|$) and an $S$-local Schwartz--Bruhat function
$f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$, the $S$-local adelic theta function is
$$
  \Phi_{\mathbb{Q}, S}(f)(g) := \sum_{u \in \mathcal{O}_{\mathbb{Q}, S}^\times} f(u \cdot g)
  \qquad (g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})).
$$
Because $\mathcal{O}_{\mathbb{Q}, S}^\times = \{\pm \prod_{v \in S_f} p_v^{k_v} : k_v \in
\mathbb{Z}\}$ acts with discrete orbits in $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$, the
series converges absolutely and locally uniformly, descends to a continuous function on
$J_{\mathbb{Q}, S} = \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) / \mathcal{O}_{\mathbb{Q},
S}^\times$, and satisfies
$$
  \left\|\Phi_{\mathbb{Q}, S}(f)(g)\right\|
    \le C_f \left\lvert\log \lvert g \rvert_{\mathbb{Q}, S}\right\rvert^{|S|-1}
$$
for all $g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$ with
$0 < \lvert g \rvert_{\mathbb{Q}, S} < T_0$. Averaging against any continuous (hence unitary)
character $\omega : J_{\mathbb{Q}, S}^1 \to \mathbb{C}^\times$ with respect to the normalized
Haar probability measure $\mu_1$ on the compact group $J_{\mathbb{Q}, S}^1$ produces the
$\omega$-isotypic adelic theta function
$$
  \Phi_{\mathbb{Q}, S, \omega}(f)(g) :=
    \int_{h \in J_{\mathbb{Q}, S}^1} \Phi_{\mathbb{Q}, S}(f)(g \cdot h)\, \omega(h)^{-1}\,
      d\mu_1(h),
$$
which satisfies the same logarithmic bound uniformly in $\omega$.

## Main declarations

* `NumberField.AdelicTheta.ratAdelicTheta`: the $S$-local adelic theta function
  $\Phi_{\mathbb{Q}, S}(f)(g)$.
* `NumberField.AdelicTheta.summable_norm_ratAdelicTheta_term`: absolute convergence of the theta
  series for every $f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ and
  $g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$.
* `NumberField.AdelicTheta.ratAdelicThetaClass`,
  `NumberField.AdelicTheta.continuous_ratAdelicTheta`,
  `NumberField.AdelicTheta.continuous_ratAdelicThetaClass`: $\mathcal{O}_{\mathbb{Q}, S}^\times$-
  invariance, descent to $J_{\mathbb{Q}, S}$, and continuity.
* `NumberField.AdelicTheta.exists_norm_ratAdelicTheta_le_log_pow`,
  `NumberField.AdelicTheta.exists_norm_ratAdelicTheta_le_log_pow_of_places`: the main
  logarithmic upper bound $\|\Phi_{\mathbb{Q}, S}(f)(g)\| \le C_f \lvert\log \lvert g
  \rvert_{\mathbb{Q}, S}\rvert^{|S|-1}$ as $\lvert g \rvert_{\mathbb{Q}, S} \to 0^+$.
* `NumberField.AdelicTheta.ratAdelicThetaChar`,
  `NumberField.AdelicTheta.exists_norm_ratAdelicThetaChar_le_log_pow`: the $\omega$-isotypic
  component $\Phi_{\mathbb{Q}, S, \omega}(f)$, its equivariance under $J_{\mathbb{Q}, S}^1$, and
  its logarithmic upper bound.
* `NumberField.AdelicTheta.ratStandardGaussian`,
  `NumberField.AdelicTheta.ratAdelicTheta_standardGaussian_one_ne_zero`: concrete non-vacuity
  witnesses showing that $\mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ and $\Phi_{\mathbb{Q}, S}$
  are nontrivially inhabited for every finite set $S_f$ of finite places of $\mathbb{Q}$.
-/

public section

open Asymptotics Filter Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory NumberField NumberField.InfinitePlace Rat.HeightOneSpectrum
  TauCeti.GlobalNumberFields Topology
open scoped NNReal NumberField SchwartzMap

namespace NumberField.AdelicTheta

section SUnitParametrization

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- The rational primes corresponding to a finite set `S_f` of finite places of `ℚ`. -/
private noncomputable def primeFinset : Finset ℕ :=
  S_f.image fun v ↦ (natGenerator v : ℕ)

private lemma prime_of_mem_primeFinset {p : ℕ} (hp : p ∈ primeFinset S_f) : p.Prime := by
  classical
  rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
  exact prime_natGenerator v

private lemma set_unit_eq_primeFinset :
    (S_f : Set (HeightOneSpectrum (𝓞 ℚ))) =
      {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ primeFinset S_f} := by
  classical
  ext v
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, primeFinset, Finset.mem_image]
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, hvw⟩
    have hprime : primesEquiv w = primesEquiv v := Subtype.ext hvw
    have hweq : w = v := primesEquiv.injective hprime
    exact hweq ▸ hw

/-- Equivalence between the subtype `S_f` and its image `primeFinset S_f` of rational primes. -/
private noncomputable def ePrimes : S_f ≃ primeFinset S_f := by
  classical
  exact Equiv.ofBijective
    (fun v : S_f ↦ ⟨(natGenerator v.1 : ℕ), Finset.mem_image_of_mem _ v.2⟩)
    ⟨fun v w h ↦ by
        have h' : (natGenerator v.1 : ℕ) = (natGenerator w.1 : ℕ) := congrArg Subtype.val h
        exact Subtype.ext (primesEquiv.injective (Subtype.ext h')),
      fun p ↦ by
        rcases Finset.mem_image.mp p.2 with ⟨v, hv, hvp⟩
        exact ⟨⟨v, hv⟩, Subtype.ext hvp⟩⟩

/-- The bijection `ℤˣ × (S_f → ℤ) ≃ O_{ℚ, S}^×` sending `(ε, k)` to
`ε * ∏ v : S_f, primeUnit S_f v ^ (k v)`. -/
noncomputable def ratSUnitSignExpEquiv :
    ℤˣ × (S_f → ℤ) ≃ (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
  classical
  have hS : ∀ p ∈ primeFinset S_f, p.Prime := fun _ hp ↦ prime_of_mem_primeFinset S_f hp
  let eSet : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ≃*
      Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ primeFinset S_f} ℚ :=
    MulEquiv.subgroupCongr (congrArg (fun s ↦ Set.unit s ℚ) (set_unit_eq_primeFinset S_f))
  let eExp : (S_f → ℤ) ≃ Multiplicative (primeFinset S_f → ℤ) :=
    (Equiv.arrowCongr (ePrimes S_f) (Equiv.refl ℤ)).trans Multiplicative.ofAdd
  exact ((Equiv.prodCongr (Equiv.refl ℤˣ) eExp).trans
    (TauCeti.sUnitsRatMulEquiv hS).symm.toEquiv).trans eSet.symm.toEquiv

/-- Explicit rational value of `ratSUnitSignExpEquiv S_f (ε, k)`:
it equals `(ε : ℚ) * ∏ v : S_f, (p_v : ℚ) ^ (k v)`. -/
theorem coe_ratSUnitSignExpEquiv (ε : ℤˣ) (k : S_f → ℤ) :
    (((ratSUnitSignExpEquiv S_f (ε, k) : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) : ℚˣ) : ℚ) =
      ((ε : ℤ) : ℚ) * ∏ v : S_f, ((natGenerator v.1 : ℕ) : ℚ) ^ (k v) := by
  classical
  unfold ratSUnitSignExpEquiv
  have hS : ∀ p ∈ primeFinset S_f, p.Prime := fun _ hp ↦ prime_of_mem_primeFinset S_f hp
  let w : ℤˣ × Multiplicative (primeFinset S_f → ℤ) :=
    (ε, Multiplicative.ofAdd (fun p : primeFinset S_f ↦ k ((ePrimes S_f).symm p)))
  have hcoe :
      ((((MulEquiv.subgroupCongr
          (congrArg (fun s ↦ Set.unit s ℚ) (set_unit_eq_primeFinset S_f))).symm
          ((TauCeti.sUnitsRatMulEquiv hS).symm w) :
            (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) : ℚˣ) : ℚ) =
        (((TauCeti.sUnitsRatMulEquiv hS).symm w : ℚˣ) : ℚ) := rfl
  change ((((MulEquiv.subgroupCongr
      (congrArg (fun s ↦ Set.unit s ℚ) (set_unit_eq_primeFinset S_f))).symm
      ((TauCeti.sUnitsRatMulEquiv hS).symm w) :
        (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) : ℚˣ) : ℚ) = _
  rw [hcoe, TauCeti.coe_sUnitsRatMulEquiv_symm_apply]
  congr 1
  refine Fintype.prod_equiv (ePrimes S_f).symm _ _ fun p ↦ ?_
  have hp : (((ePrimes S_f) ((ePrimes S_f).symm p) : primeFinset S_f) : ℕ) = (p : ℕ) :=
    congrArg Subtype.val ((ePrimes S_f).apply_symm_apply p)
  change ((p : ℕ) : ℚ) ^ (k ((ePrimes S_f).symm p)) =
    ((natGenerator ((ePrimes S_f).symm p).1 : ℕ) : ℚ) ^ (k ((ePrimes S_f).symm p))
  rw [← hp]
  rfl

/-- At each finite place `v ∈ S_f`, the `v`-adic norm of `ratSUnitSignExpEquiv S_f (ε, k)` is
`p_v ^ (-(k v))`. -/
theorem norm_ratSUnitEmbed_signExp_snd (ε : ℤˣ) (k : S_f → ℤ) (v : S_f) :
    ‖((ratSUnitEmbed S_f (ratSUnitSignExpEquiv S_f (ε, k)) : RatSIdele S_f) : RatSAdele S_f).2 v‖ =
      ((natGenerator v.1 : ℕ) : ℝ) ^ (-(k v)) := by
  classical
  rw [coe_ratSUnitEmbed, ratSAdeleDiag_snd, coe_ratSUnitSignExpEquiv, map_mul, map_prod,
    norm_mul, norm_prod]
  have hε : ‖algebraMap ℚ (v.1.adicCompletion ℚ) ((ε : ℤ) : ℚ)‖ = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [hε, one_mul, Finset.prod_eq_single v]
  · rw [map_zpow₀, norm_zpow, norm_algebraMap_natGenerator, inv_zpow, ← zpow_neg]
  · intro w _ hwv
    have hne : v.1 ≠ w.1 := fun h ↦ hwv (Subtype.ext h.symm)
    rw [map_zpow₀, norm_zpow, norm_algebraMap_natGenerator_of_ne hne, one_zpow]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- At the archimedean place, the norm of `ratSUnitSignExpEquiv S_f (ε, k)` is
`∏ v : S_f, p_v ^ (k v)`. -/
theorem norm_ratSUnitEmbed_signExp_fst (ε : ℤˣ) (k : S_f → ℤ) :
    ‖((ratSUnitEmbed S_f (ratSUnitSignExpEquiv S_f (ε, k)) : RatSIdele S_f) : RatSAdele S_f).1‖ =
      ∏ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (k v) := by
  rw [← norm_ratRealEquiv, coe_ratSUnitEmbed, ratRealEquiv_ratSAdeleDiag_fst,
    coe_ratSUnitSignExpEquiv]
  push_cast
  rw [abs_mul]
  have hε : |((ε : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hprod_pos : 0 ≤ ∏ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (k v) :=
    Finset.prod_nonneg fun v _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
  rw [hε, one_mul, abs_of_nonneg hprod_pos]

end SUnitParametrization

section AdelicTheta

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- The $S$-local adelic theta function over $\mathbb{Q}$:
$$
  \Phi_{\mathbb{Q}, S}(f)(g) := \sum_{u \in \mathcal{O}_{\mathbb{Q}, S}^\times} f(u \cdot g)
$$
for $f : \mathbb{A}_{\mathbb{Q}, S} \to \mathbb{C}$ and
$g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$. -/
@[expose] noncomputable def ratAdelicTheta (f : RatSAdele S_f → ℂ) (g : RatSIdele S_f) : ℂ :=
  ∑' u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
    f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)

/-- Auxiliary majorant function on `(0, ∞)` arising from the domination parameters `(C, A, N)`
of an $S$-local Schwartz--Bruhat function: `min C (A * t ^ (-N))` for `t ≥ 1` and `C` for
`t < 1` (implemented as a complex scalar so `LatticeDecay` applies directly). -/
private noncomputable def archMajorant (C A : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ((if 1 ≤ t then min C (A * t ^ (-(N : ℝ))) else C : ℝ) : ℂ)

private lemma archMajorant_norm_le_C {C A : ℝ} (hC : 0 < C) (hA : 0 < A) (N : ℕ) {t : ℝ}
    (ht : 0 < t) : ‖archMajorant C A N t‖ ≤ C := by
  unfold archMajorant
  rw [Complex.norm_real]
  split_ifs with h1
  · have hpos : 0 ≤ min C (A * t ^ (-(N : ℝ))) :=
      le_min hC.le (mul_nonneg hA.le (Real.rpow_nonneg ht.le _))
    rw [Real.norm_of_nonneg hpos]
    exact min_le_left _ _
  · rw [Real.norm_of_nonneg hC.le]

private lemma archMajorant_norm_le_dec {C A : ℝ} (hC : 0 < C) (hA : 0 < A) (N : ℕ) {t : ℝ}
    (ht : 1 ≤ t) : ‖archMajorant C A N t‖ ≤ A * t ^ (-(N : ℝ)) := by
  unfold archMajorant
  rw [ite_eq_left ht, Complex.norm_real]
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpos : 0 ≤ min C (A * t ^ (-(N : ℝ))) :=
    le_min hC.le (mul_nonneg hA.le (Real.rpow_nonneg ht0.le _))
  rw [Real.norm_of_nonneg hpos]
  exact min_le_right _ _

private lemma norm_le_archMajorant {C A : ℝ} (hC : 0 < C) (hA : 0 < A) {N : ℕ}
    {z : ℂ} {t : ℝ} (ht : 0 < t) (hbdd : ‖z‖ ≤ C)
    (hdec : 1 ≤ t → ‖z‖ ≤ A * t ^ (-(N : ℝ))) :
    ‖z‖ ≤ ‖archMajorant C A N t‖ := by
  unfold archMajorant
  rw [Complex.norm_real]
  split_ifs with h1
  · have hpos : 0 ≤ min C (A * t ^ (-(N : ℝ))) :=
      le_min hC.le (mul_nonneg hA.le (Real.rpow_nonneg ht.le _))
    rw [Real.norm_of_nonneg hpos]
    exact le_min hbdd (hdec h1)
  · rw [Real.norm_of_nonneg hC.le]
    exact hbdd

/-- **Core lattice comparison for a normalized $S$-local idele**: if $g \in \mathrm{GL}_1(\mathbb{A}
_{\mathbb{Q}, S})$ has $\|g_v\|_v = 1$ at every $v \in S_f$, and $f$ satisfies the domination
parameters `(r, C, A, N)` with `N ≥ 1`, then:
1. the series `u ↦ ‖f (u * g)‖` is summable over $\mathcal{O}_{\mathbb{Q}, S}^\times$;
2. its sum is bounded by `2 * ∑' k : Fin S_f.card → ℕ, ‖archMajorant C A N ((∏ j, p_j ^ k_j) *
   t_eff)‖`, where `t_eff = (∏ v, p_v ^ (-r_v)) * |g|_S`. -/
private lemma summable_and_tsum_le_of_fin_norm_eq_one
    {f : RatSAdele S_f → ℂ} {r : S_f → ℕ} {C A : ℝ} {N : ℕ}
    (hC : 0 < C) (hA : 0 < A) (hN : 0 < N)
    (hsupp : ∀ x : RatSAdele S_f,
      (∃ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) < ‖x.2 v‖) → f x = 0)
    (hbdd : ∀ x : RatSAdele S_f, ‖f x‖ ≤ C)
    (hdec : ∀ x : RatSAdele S_f, 1 ≤ ‖x.1‖ → ‖f x‖ ≤ A * ‖x.1‖ ^ (-(N : ℝ)))
    {g : RatSIdele S_f} (hg_fin : ∀ v : S_f, ‖(g : RatSAdele S_f).2 v‖ = 1) :
    let e : S_f ≃ Fin S_f.card := Fintype.equivFinOfCardEq (Fintype.card_coe S_f)
    let a : Fin S_f.card → ℝ := fun j ↦ ((natGenerator (e.symm j).1 : ℕ) : ℝ)
    let c_r : ℝ := ∏ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (-(r v : ℤ))
    Summable (fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
      ‖f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)‖) ∧
    ∑' u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
      ‖f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)‖ ≤
      2 * ∑' k : Fin S_f.card → ℕ,
        ‖archMajorant C A N
          ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f g))‖ := by
  classical
  intro e a c_r
  have ha : ∀ j : Fin S_f.card, 1 < a j := fun j ↦ by
    dsimp only [a]
    exact_mod_cast (prime_natGenerator (e.symm j).1).one_lt
  have ha_pos : ∀ j : Fin S_f.card, 0 < a j := fun j ↦ zero_lt_one.trans (ha j)
  have hc_r_pos : 0 < c_r :=
    Finset.prod_pos fun v _ ↦ zpow_pos (by exact_mod_cast (prime_natGenerator v.1).pos) _
  have hg_inf : ‖(g : RatSAdele S_f).1‖ = ratSIdeleNormReal S_f g :=
    (ratSIdeleNormReal_eq_norm_fst_of_fin_eq_one S_f hg_fin).symm
  have ht_pos : 0 < c_r * ratSIdeleNormReal S_f g := mul_pos hc_r_pos (ratSIdeleNormReal_pos S_f g)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- The bounding lattice series over `Fin S_f.card → ℕ` is summable by `LatticeDecay`.
  have hlattice_summable :
      Summable (fun k : Fin S_f.card → ℕ ↦
        ‖archMajorant C A N
          ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f g))‖) :=
    summable_norm_comp_pow_mul ha hN_pos hA one_pos
      (ϕ := archMajorant C A N)
      (fun t ht ↦ archMajorant_norm_le_C hC hA N ht)
      (fun t ht ↦ archMajorant_norm_le_dec hC hA N ht) ht_pos
  -- Reparametrize `S_f.unit ℚ` via `ratSUnitSignExpEquiv S_f : ℤˣ × (S_f → ℤ) ≃ S_f.unit ℚ`.
  let F : ℤˣ × (S_f → ℤ) → ℝ := fun p ↦
    ‖f ((ratSUnitEmbed S_f (ratSUnitSignExpEquiv S_f p) * g : RatSIdele S_f) : RatSAdele S_f)‖
  -- For any `p = (ε, k)`, if `∃ v, k v < -(r v)` then `F p = 0`.
  have hF_zero : ∀ p : ℤˣ × (S_f → ℤ), (∃ v : S_f, p.2 v < -(r v : ℤ)) → F p = 0 := by
    rintro ⟨ε, k⟩ ⟨v, hv⟩
    dsimp only [F]
    dsimp only at hv
    have hnorm_v :
        ‖((ratSUnitEmbed S_f (ratSUnitSignExpEquiv S_f (ε, k)) * g : RatSIdele S_f) :
          RatSAdele S_f).2 v‖ = ((natGenerator v.1 : ℕ) : ℝ) ^ (-(k v)) := by
      rw [Units.val_mul, Prod.snd_mul, Pi.mul_apply, norm_mul, norm_ratSUnitEmbed_signExp_snd,
        hg_fin v, mul_one]
    have hp : (1 : ℝ) < (natGenerator v.1 : ℕ) := by
      exact_mod_cast (prime_natGenerator v.1).one_lt
    have hgt : ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) <
        ‖((ratSUnitEmbed S_f (ratSUnitSignExpEquiv S_f (ε, k)) * g : RatSIdele S_f) :
          RatSAdele S_f).2 v‖ := by
      rw [hnorm_v, ← zpow_natCast]
      exact (zpow_lt_zpow_iff_right₀ hp).mpr (by omega)
    rw [hsupp _ ⟨v, hgt⟩, norm_zero]
  -- Embed `ℤˣ × (Fin S_f.card → ℕ)` into `ℤˣ × (S_f → ℤ)` by shifting `k v := n (e v) - r v`.
  let shift : ℤˣ × (Fin S_f.card → ℕ) → ℤˣ × (S_f → ℤ) :=
    fun q ↦ (q.1, fun v ↦ (q.2 (e v) : ℤ) - (r v : ℤ))
  have hshift_inj : Function.Injective shift := by
    rintro ⟨ε₁, n₁⟩ ⟨ε₂, n₂⟩ h
    have h1 : ε₁ = ε₂ := congrArg Prod.fst h
    have h2 : ∀ v : S_f, (n₁ (e v) : ℤ) - (r v : ℤ) = (n₂ (e v) : ℤ) - (r v : ℤ) :=
      congrFun (congrArg Prod.snd h)
    refine Prod.ext h1 (funext fun j ↦ ?_)
    have hj : (n₁ j : ℤ) - (r (e.symm j) : ℤ) = (n₂ j : ℤ) - (r (e.symm j) : ℤ) := by
      simpa [e.apply_symm_apply] using h2 (e.symm j)
    dsimp only
    omega
  -- Outside `Set.range shift`, `F` vanishes identically.
  have hF_outside : ∀ p : ℤˣ × (S_f → ℤ), p ∉ Set.range shift → F p = 0 := by
    rintro ⟨ε, k⟩ hnot
    by_contra hne
    apply hnot
    have hge : ∀ v : S_f, -(r v : ℤ) ≤ k v := by
      intro v
      by_contra hlt
      exact hne (hF_zero (ε, k) ⟨v, not_le.mp hlt⟩)
    refine ⟨(ε, fun j ↦ (k (e.symm j) + (r (e.symm j) : ℤ)).toNat),
      Prod.ext rfl (funext fun v ↦ ?_)⟩
    dsimp only [shift]
    have hnn : 0 ≤ k v + (r v : ℤ) := by linarith [hge v]
    rw [e.symm_apply_apply]
    omega
  -- Pointwise domination on `ℤˣ × (Fin S_f.card → ℕ)`.
  let G : ℤˣ × (Fin S_f.card → ℕ) → ℝ := fun q ↦
    ‖archMajorant C A N ((∏ j : Fin S_f.card, a j ^ q.2 j) * (c_r * ratSIdeleNormReal S_f g))‖
  have hFG_le : ∀ q : ℤˣ × (Fin S_f.card → ℕ), F (shift q) ≤ G q := by
    rintro ⟨ε, n⟩
    dsimp only [F, G, shift]
    set x : RatSAdele S_f :=
      ((ratSUnitEmbed S_f (ratSUnitSignExpEquiv S_f (ε, fun v ↦ (n (e v) : ℤ) - (r v : ℤ))) * g :
        RatSIdele S_f) : RatSAdele S_f)
    have hx_norm : ‖x.1‖ =
        (∏ j : Fin S_f.card, a j ^ n j) * (c_r * ratSIdeleNormReal S_f g) := by
      have h1 : ‖x.1‖ =
          (∏ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ ((n (e v) : ℤ) - (r v : ℤ))) *
            ratSIdeleNormReal S_f g := by
        simp only [x, Units.val_mul, Prod.fst_mul, norm_mul, norm_ratSUnitEmbed_signExp_fst, hg_inf]
      have h2 :
          (∏ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ ((n (e v) : ℤ) - (r v : ℤ))) =
            (∏ j : Fin S_f.card, a j ^ n j) * c_r := by
        have hsplit : ∀ v : S_f,
            ((natGenerator v.1 : ℕ) : ℝ) ^ ((n (e v) : ℤ) - (r v : ℤ)) =
              ((natGenerator v.1 : ℕ) : ℝ) ^ (n (e v)) *
                ((natGenerator v.1 : ℕ) : ℝ) ^ (-(r v : ℤ)) := fun v ↦ by
          have hp_pos : (0 : ℝ) < (natGenerator v.1 : ℕ) := by
            exact_mod_cast (prime_natGenerator v.1).pos
          rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_natCast]
        simp_rw [hsplit, Finset.prod_mul_distrib]
        congr 1
        refine Fintype.prod_equiv e _ _ fun v ↦ ?_
        simp only [a, e.symm_apply_apply]
      rw [h1, h2, mul_assoc]
    have hx_pos : 0 < ‖x.1‖ := by
      rw [hx_norm]
      exact mul_pos (Finset.prod_pos fun j _ ↦ pow_pos (ha_pos j) _) ht_pos
    rw [← hx_norm]
    exact norm_le_archMajorant hC hA hx_pos (hbdd x) (hdec x)
  have hG_summable : Summable G := by
    have hprod : Summable (fun q : ℤˣ × (Fin S_f.card → ℕ) ↦
        (1 : ℝ) * ‖archMajorant C A N
          ((∏ j : Fin S_f.card, a j ^ q.2 j) * (c_r * ratSIdeleNormReal S_f g))‖) :=
      (Summable.of_finite (f := fun _ : ℤˣ ↦ (1 : ℝ))).mul_of_nonneg hlattice_summable
        (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
    simpa only [one_mul] using hprod
  have hFshift_summable : Summable (fun q ↦ F (shift q)) :=
    hG_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFG_le
  have hF_summable : Summable F :=
    (Function.Injective.summable_iff hshift_inj hF_outside).mp hFshift_summable
  have hsum_unit : Summable (fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
      ‖f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)‖) :=
    (ratSUnitSignExpEquiv S_f).summable_iff.mp hF_summable
  refine ⟨hsum_unit, ?_⟩
  have hF_supp : Function.support F ⊆ Set.range shift := fun p hp ↦ by
    by_contra hnot
    exact hp (hF_outside p hnot)
  have htsum_eq :
      (∑' u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
        ‖f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)‖) =
        ∑' q : ℤˣ × (Fin S_f.card → ℕ), F (shift q) := by
    rw [← (ratSUnitSignExpEquiv S_f).tsum_eq,
      ← Function.Injective.tsum_eq hshift_inj hF_supp]
  have hG_tsum :
      (∑' q : ℤˣ × (Fin S_f.card → ℕ), G q) =
        2 * ∑' k : Fin S_f.card → ℕ,
          ‖archMajorant C A N
            ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f g))‖ := by
    rw [hG_summable.tsum_prod]
    have hcard : ∑' _ε : ℤˣ, (∑' k : Fin S_f.card → ℕ,
        ‖archMajorant C A N
          ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f g))‖) =
        2 * ∑' k : Fin S_f.card → ℕ,
          ‖archMajorant C A N
            ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f g))‖ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
      have h2 : Fintype.card ℤˣ = 2 := by decide
      rw [h2, nsmul_eq_mul, Nat.cast_ofNat]
    exact hcard
  rw [htsum_eq, ← hG_tsum]
  exact hFshift_summable.tsum_le_tsum hFG_le hG_summable

/-- **Absolute convergence of the $S$-local adelic theta series**: for every
$f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ and every
$g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$, the series
$\sum_{u \in \mathcal{O}_{\mathbb{Q}, S}^\times} \|f(u \cdot g)\|$ converges. -/
theorem summable_norm_ratAdelicTheta_term {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f)
    (g : RatSIdele S_f) :
    Summable fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
      ‖f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)‖ := by
  obtain ⟨r, C, A, hC, hA, hsupp, hbdd, hdec⟩ := RatSSchwartz.exists_domination S_f hf 2
  obtain ⟨u₀, _, hu₀_fin⟩ := exists_sUnit_mul_canonical S_f g
  have hsum_norm := (summable_and_tsum_le_of_fin_norm_eq_one S_f hC hA (by decide : 0 < 2)
    hsupp hbdd hdec hu₀_fin).1
  -- Reindex by `u ↦ u * u₀`.
  have heq : (fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
      ‖f ((ratSUnitEmbed S_f u * (ratSUnitEmbed S_f u₀ * g) : RatSIdele S_f) : RatSAdele S_f)‖) =
      (fun u ↦ ‖f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f)‖) ∘
        (Equiv.mulRight u₀) := by
    funext u
    simp only [Function.comp_apply, Equiv.coe_mulRight, map_mul, mul_assoc]
  rw [heq] at hsum_norm
  exact (Equiv.mulRight u₀).summable_iff.mp hsum_norm

/-- Summability of the complex terms $u \mapsto f(u \cdot g)$ for
$f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$. -/
theorem summable_ratAdelicTheta_term {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f)
    (g : RatSIdele S_f) :
    Summable fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
      f ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f) :=
  (summable_norm_ratAdelicTheta_term S_f hf g).of_norm

/-- **$\mathcal{O}_{\mathbb{Q}, S}^\times$-invariance**: for every rational $S$-unit $u$,
$\Phi_{\mathbb{Q}, S}(f)(u \cdot g) = \Phi_{\mathbb{Q}, S}(f)(g)$. -/
theorem ratAdelicTheta_mul_sUnit (f : RatSAdele S_f → ℂ)
    (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) (g : RatSIdele S_f) :
    ratAdelicTheta S_f f (ratSUnitEmbed S_f u * g) = ratAdelicTheta S_f f g := by
  unfold ratAdelicTheta
  have h : ∀ v : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
      f ((ratSUnitEmbed S_f v * (ratSUnitEmbed S_f u * g) : RatSIdele S_f) : RatSAdele S_f) =
      f ((ratSUnitEmbed S_f (Equiv.mulRight u v) * g : RatSIdele S_f) : RatSAdele S_f) := by
    intro v
    simp only [Equiv.coe_mulRight, map_mul, mul_assoc]
  simp_rw [h]
  exact (Equiv.mulRight u).tsum_eq
    (fun v ↦ f ((ratSUnitEmbed S_f v * g : RatSIdele S_f) : RatSAdele S_f))

/-- Right multiplication by a rational $S$-unit also leaves $\Phi_{\mathbb{Q}, S}(f)$
invariant. -/
theorem ratAdelicTheta_mul_sUnit_right (f : RatSAdele S_f → ℂ)
    (g : RatSIdele S_f) (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    ratAdelicTheta S_f f (g * ratSUnitEmbed S_f u) = ratAdelicTheta S_f f g := by
  rw [mul_comm, ratAdelicTheta_mul_sUnit]

/-- Descent of $\Phi_{\mathbb{Q}, S}(f)$ to the $S$-local idele class group
$J_{\mathbb{Q}, S} = \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) / \mathcal{O}_{\mathbb{Q},
S}^\times$. -/
@[expose] noncomputable def ratAdelicThetaClass (f : RatSAdele S_f → ℂ) :
    RatSIdeleClassGroup S_f → ℂ :=
  Quotient.lift (ratAdelicTheta S_f f) fun g₁ g₂ h ↦ by
    have hrel : g₁⁻¹ * g₂ ∈ (ratSUnitEmbed S_f).range :=
      QuotientGroup.leftRel_apply.mp h
    rcases hrel with ⟨u, hu⟩
    have hg₂ : g₂ = ratSUnitEmbed S_f u * g₁ := by
      have hmul := congrArg (g₁ * ·) hu
      simp only [mul_inv_cancel_left] at hmul
      rw [← hmul, mul_comm]
    rw [hg₂, ratAdelicTheta_mul_sUnit]

@[simp]
theorem ratAdelicThetaClass_mk (f : RatSAdele S_f → ℂ) (g : RatSIdele S_f) :
    ratAdelicThetaClass S_f f (g : RatSIdeleClassGroup S_f) = ratAdelicTheta S_f f g := rfl

/-- **Continuity of $\Phi_{\mathbb{Q}, S}(f)$ on $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$**:
for every $f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$, the theta series converges uniformly on
a neighborhood of every $g_0 \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$ and hence defines a
continuous function. -/
@[continuity, fun_prop]
theorem continuous_ratAdelicTheta {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f) :
    Continuous (ratAdelicTheta S_f f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨r, C, A, hC, hA, hsupp, hbdd, hdec⟩ := RatSSchwartz.exists_domination S_f hf 2
  obtain ⟨u₀, _, hu₀_fin⟩ := exists_sUnit_mul_canonical S_f g₀
  -- Replace `g₀` by `w₀ = u₀ * g₀` (whose finite-place norms are all `1`).
  set w₀ : RatSIdele S_f := ratSUnitEmbed S_f u₀ * g₀
  have hw₀_inf_pos : 0 < ‖(w₀ : RatSAdele S_f).1‖ := norm_ratSAdele_fst_pos S_f w₀
  -- Open neighborhood `U` of `w₀` where `‖w_∞‖ > ‖w₀_∞‖ / 2` and `‖w_v‖ = 1` for all `v ∈ S_f`.
  let U : Set (RatSIdele S_f) :=
    {w | ‖(w₀ : RatSAdele S_f).1‖ / 2 < ‖(w : RatSAdele S_f).1‖} ∩
      ⋂ v : S_f, {w | ‖(w : RatSAdele S_f).2 v‖ = 1}
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun v ↦ ?_)
    · exact isOpen_lt continuous_const
        (continuous_norm.comp (continuous_fst.comp Units.continuous_val))
    · have hcoord : Continuous (fun w : RatSIdele S_f ↦ (w : RatSAdele S_f).2 v) :=
        (continuous_apply v).comp (continuous_snd.comp Units.continuous_val)
      exact (isOpen_adicCompletion_norm_eq_one v.1).preimage hcoord
  have hw₀_mem : w₀ ∈ U := by
    refine ⟨half_lt_self hw₀_inf_pos, Set.mem_iInter.mpr fun v ↦ hu₀_fin v⟩
  -- Build a single summable majorant `M u` valid for all `w ∈ U`.
  let tmin : ℝ := ‖(w₀ : RatSAdele S_f).1‖ / 2
  have htmin_pos : 0 < tmin := half_pos hw₀_inf_pos
  -- Choose `g_min` with archimedean norm `tmin` and finite norms `1`.
  let tminNN : ℝ≥0 := ⟨tmin, htmin_pos.le⟩
  have htminNN_ne : tminNN ≠ 0 := fun h0 ↦ htmin_pos.ne' (congrArg NNReal.toReal h0)
  let g_min : RatSIdele S_f := ratSIdeleNormSection S_f (Units.mk0 tminNN htminNN_ne)
  have hg_min_fin : ∀ v : S_f, ‖(g_min : RatSAdele S_f).2 v‖ = 1 := fun v ↦ by
    change ‖(1 : v.1.adicCompletion ℚ)‖ = 1
    exact norm_one
  have hg_min_norm : ratSIdeleNormReal S_f g_min = tmin := by
    have hsec : ratSIdeleNorm S_f g_min = Units.mk0 tminNN htminNN_ne :=
      ratSIdeleNorm_section S_f (Units.mk0 tminNN htminNN_ne)
    rw [← coe_ratSIdeleNorm, hsec]
    rfl
  -- Majorant function on `RatSAdele S_f`: `0` outside the `p_v ^ r_v` box, else `archMajorant`.
  let maj : RatSAdele S_f → ℂ := fun x ↦
    if ∃ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) < ‖x.2 v‖ then 0
    else archMajorant C A 2 ‖x.1‖
  have hmaj_supp : ∀ x : RatSAdele S_f,
      (∃ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) < ‖x.2 v‖) → maj x = 0 := by
    intro x hx
    dsimp only [maj]
    exact ite_eq_left hx
  have hmaj_bdd : ∀ x : RatSAdele S_f, ‖maj x‖ ≤ C := by
    intro x
    dsimp only [maj]
    split_ifs
    · simpa using hC.le
    · by_cases hx0 : ‖x.1‖ = 0
      · unfold archMajorant
        rw [hx0, Complex.norm_real]
        split_ifs with h1
        · norm_num at h1
        · rw [Real.norm_of_nonneg hC.le]
      · exact archMajorant_norm_le_C hC hA 2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))
  have hmaj_dec : ∀ x : RatSAdele S_f, 1 ≤ ‖x.1‖ → ‖maj x‖ ≤ A * ‖x.1‖ ^ (-(2 : ℝ)) := by
    intro x hx
    dsimp only [maj]
    split_ifs
    · rw [norm_zero]
      exact mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg _) _)
    · exact archMajorant_norm_le_dec hC hA 2 hx
  have hmaj_summable :
      Summable fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
        ‖maj ((ratSUnitEmbed S_f u * g_min : RatSIdele S_f) : RatSAdele S_f)‖ :=
    (summable_and_tsum_le_of_fin_norm_eq_one S_f hC hA (by decide : 0 < 2)
      hmaj_supp hmaj_bdd hmaj_dec hg_min_fin).1
  -- For every `u` and `w ∈ U`, `‖f (u * w)‖ ≤ ‖maj (u * g_min)‖`.
  have hdom : ∀ (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) (w : RatSIdele S_f),
      w ∈ U →
      ‖f ((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f)‖ ≤
        ‖maj ((ratSUnitEmbed S_f u * g_min : RatSIdele S_f) : RatSAdele S_f)‖ := by
    intro u w hw
    have hw_fin : ∀ v : S_f, ‖(w : RatSAdele S_f).2 v‖ = 1 := fun v ↦ Set.mem_iInter.mp hw.2 v
    have hfin_eq : ∀ v : S_f,
        ‖((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f).2 v‖ =
          ‖((ratSUnitEmbed S_f u * g_min : RatSIdele S_f) : RatSAdele S_f).2 v‖ := fun v ↦ by
      simp only [Units.val_mul, Prod.snd_mul, Pi.mul_apply, norm_mul, hw_fin v, hg_min_fin v]
    by_cases hout : ∃ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) <
        ‖((ratSUnitEmbed S_f u * g_min : RatSIdele S_f) : RatSAdele S_f).2 v‖
    · rcases hout with ⟨v, hv⟩
      rw [← hfin_eq v] at hv
      rw [hsupp _ ⟨v, hv⟩, norm_zero]
      exact norm_nonneg _
    · dsimp only [maj]
      rw [ite_eq_right hout]
      have hg_min_inf : ‖(g_min : RatSAdele S_f).1‖ = tmin :=
        (ratSIdeleNormReal_eq_norm_fst_of_fin_eq_one S_f hg_min_fin).symm.trans hg_min_norm
      have hinf_le :
          ‖((ratSUnitEmbed S_f u * g_min : RatSIdele S_f) : RatSAdele S_f).1‖ ≤
            ‖((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f).1‖ := by
        simp only [Units.val_mul, Prod.fst_mul, norm_mul, hg_min_inf]
        exact mul_le_mul_of_nonneg_left hw.1.le (norm_nonneg _)
      have hinf_pos :
          0 < ‖((ratSUnitEmbed S_f u * g_min : RatSIdele S_f) : RatSAdele S_f).1‖ :=
        norm_ratSAdele_fst_pos S_f (ratSUnitEmbed S_f u * g_min)
      refine norm_le_archMajorant hC hA hinf_pos (hbdd _) fun h1 ↦ ?_
      have h1w : 1 ≤ ‖((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f).1‖ :=
        h1.trans hinf_le
      refine (hdec _ h1w).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hA.le
      exact Real.rpow_le_rpow_of_nonpos hinf_pos hinf_le (by norm_num)
  have hcontOn : ContinuousOn (ratAdelicTheta S_f f) U := by
    refine continuousOn_tsum (fun u ↦ ?_) hmaj_summable hdom
    have hcont : Continuous fun w : RatSIdele S_f ↦
        f ((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f) :=
      (RatSSchwartz.continuous S_f hf).comp
        (Units.continuous_val.comp (continuous_const.mul continuous_id))
    exact hcont.continuousOn
  have hcontAt_w₀ : ContinuousAt (ratAdelicTheta S_f f) w₀ :=
    hcontOn.continuousAt (hU_open.mem_nhds hw₀_mem)
  -- Pull back continuity from `w₀ = u₀ * g₀` to `g₀` using `ratAdelicTheta_mul_sUnit`.
  have hcomp : ratAdelicTheta S_f f =
      (ratAdelicTheta S_f f) ∘ fun g : RatSIdele S_f ↦ ratSUnitEmbed S_f u₀ * g := by
    funext g
    simp [Function.comp_apply, ratAdelicTheta_mul_sUnit]
  rw [hcomp]
  exact hcontAt_w₀.comp ((continuous_const.mul continuous_id).continuousAt)

/-- The descended $S$-local adelic theta function on $J_{\mathbb{Q}, S}$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_ratAdelicThetaClass {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f) :
    Continuous (ratAdelicThetaClass S_f f) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  exact continuous_ratAdelicTheta S_f hf

/-- **Main logarithmic upper bound for $\Phi_{\mathbb{Q}, S}(f)$**: for every finite set $S_f$ of
finite places of $\mathbb{Q}$ (representing $S = \{\infty\} \cup S_f$, so $|S| - 1 = |S_f|$) and
every $S$-local Schwartz--Bruhat function $f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$, there
exist constants $T_0 > 0$ and $C_f > 0$ depending only on $S_f$ and $f$ such that
$$
  \left\|\Phi_{\mathbb{Q}, S}(f)(g)\right\|
    \le C_f \left\lvert\log \lvert g \rvert_{\mathbb{Q}, S}\right\rvert^{|S_f|}
$$
for all $g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$ with
$\lvert g \rvert_{\mathbb{Q}, S} < T_0$. -/
theorem exists_norm_ratAdelicTheta_le_log_pow {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f) :
    ∃ T₀ > 0, ∃ C_f > 0, ∀ g : RatSIdele S_f, ratSIdeleNormReal S_f g < T₀ →
      ‖ratAdelicTheta S_f f g‖ ≤ C_f * |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card := by
  classical
  obtain ⟨r, C, A, hC, hA, hsupp, hbdd, hdec⟩ := RatSSchwartz.exists_domination S_f hf 2
  let e : S_f ≃ Fin S_f.card := Fintype.equivFinOfCardEq (Fintype.card_coe S_f)
  let a : Fin S_f.card → ℝ := fun j ↦ ((natGenerator (e.symm j).1 : ℕ) : ℝ)
  have ha : ∀ j : Fin S_f.card, 1 < a j := fun j ↦ by
    dsimp only [a]
    exact_mod_cast (prime_natGenerator (e.symm j).1).one_lt
  let c_r : ℝ := ∏ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (-(r v : ℤ))
  have hc_r_pos : 0 < c_r :=
    Finset.prod_pos fun v _ ↦ zpow_pos (by exact_mod_cast (prime_natGenerator v.1).pos) _
  -- Apply the multiplicative lattice decay estimate (`LatticeDecay`) to `archMajorant C A 2`.
  obtain ⟨T_lat, hT_lat_pos, C_lat, hC_lat_pos, hlat⟩ :=
    exists_tsum_norm_comp_pow_mul_le_log_pow (M := S_f.card) ha (N := (2 : ℝ)) (by norm_num)
      hA one_pos hC (fun t ht ↦ archMajorant_norm_le_C hC hA 2 ht)
      (fun t ht ↦ archMajorant_norm_le_dec hC hA 2 ht)
  -- Choose `T₀` so `c_r * t < T_lat` and `|log (c_r * t)| ≤ (1 + |log c_r|) * |log t|`.
  let T₀ : ℝ := min (Real.exp (-1)) (T_lat / c_r)
  have hT₀_pos : 0 < T₀ := lt_min (Real.exp_pos _) (div_pos hT_lat_pos hc_r_pos)
  let K_r : ℝ := 1 + |Real.log c_r|
  have hK_r_pos : 0 < K_r := by positivity
  let C_f : ℝ := 2 * C_lat * K_r ^ S_f.card
  have hC_f_pos : 0 < C_f := by positivity
  refine ⟨T₀, hT₀_pos, C_f, hC_f_pos, fun g hg_lt ↦ ?_⟩
  -- Move `g` into the fundamental domain `w = u * g` with `‖w_v‖ = 1` for all `v ∈ S_f`.
  obtain ⟨u, _, hu_fin⟩ := exists_sUnit_mul_canonical S_f g
  set w : RatSIdele S_f := ratSUnitEmbed S_f u * g
  have hw_norm : ratSIdeleNormReal S_f w = ratSIdeleNormReal S_f g := by
    rw [ratSIdeleNormReal_mul, ratSIdeleNormReal_ratSUnitEmbed, one_mul]
  have htheta_eq : ratAdelicTheta S_f f g = ratAdelicTheta S_f f w :=
    (ratAdelicTheta_mul_sUnit S_f f u g).symm
  have hcore := summable_and_tsum_le_of_fin_norm_eq_one S_f hC hA (by decide : 0 < 2)
    hsupp hbdd hdec hu_fin
  have hnorm_le_tsum : ‖ratAdelicTheta S_f f w‖ ≤
      ∑' v : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
        ‖f ((ratSUnitEmbed S_f v * w : RatSIdele S_f) : RatSAdele S_f)‖ :=
    norm_tsum_le_tsum_norm hcore.1
  have ht_pos : 0 < ratSIdeleNormReal S_f g := ratSIdeleNormReal_pos S_f g
  have hct_pos : 0 < c_r * ratSIdeleNormReal S_f g := mul_pos hc_r_pos ht_pos
  have hct_lt : c_r * ratSIdeleNormReal S_f g < T_lat := by
    have hlt_div : ratSIdeleNormReal S_f g < T_lat / c_r := hg_lt.trans_le (min_le_right _ _)
    have := (lt_div_iff₀ hc_r_pos).mp hlt_div
    linarith
  have hlat_bound := hlat (c_r * ratSIdeleNormReal S_f g) hct_pos hct_lt
  have hlog_ge_one : 1 ≤ |Real.log (ratSIdeleNormReal S_f g)| := by
    have hle_exp : ratSIdeleNormReal S_f g ≤ Real.exp (-1) :=
      hg_lt.le.trans (min_le_left _ _)
    have hlog_le : Real.log (ratSIdeleNormReal S_f g) ≤ -1 := by
      calc Real.log (ratSIdeleNormReal S_f g)
          ≤ Real.log (Real.exp (-1)) := Real.log_le_log ht_pos hle_exp
        _ = -1 := Real.log_exp (-1)
    rw [abs_of_neg (by linarith)]
    linarith
  have hlog_ct_le :
      |Real.log (c_r * ratSIdeleNormReal S_f g)| ≤ K_r * |Real.log (ratSIdeleNormReal S_f g)| := by
    rw [Real.log_mul hc_r_pos.ne' ht_pos.ne']
    calc |Real.log c_r + Real.log (ratSIdeleNormReal S_f g)|
        ≤ |Real.log c_r| + |Real.log (ratSIdeleNormReal S_f g)| := abs_add_le _ _
      _ ≤ |Real.log c_r| * |Real.log (ratSIdeleNormReal S_f g)| +
            |Real.log (ratSIdeleNormReal S_f g)| := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hlog_ge_one
      _ = K_r * |Real.log (ratSIdeleNormReal S_f g)| := by dsimp only [K_r]; ring
  calc ‖ratAdelicTheta S_f f g‖
      = ‖ratAdelicTheta S_f f w‖ := by rw [htheta_eq]
    _ ≤ ∑' v : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
          ‖f ((ratSUnitEmbed S_f v * w : RatSIdele S_f) : RatSAdele S_f)‖ := hnorm_le_tsum
    _ ≤ 2 * ∑' k : Fin S_f.card → ℕ,
          ‖archMajorant C A 2
            ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f w))‖ := hcore.2
    _ = 2 * ∑' k : Fin S_f.card → ℕ,
          ‖archMajorant C A 2
            ((∏ j : Fin S_f.card, a j ^ k j) * (c_r * ratSIdeleNormReal S_f g))‖ := by
          rw [hw_norm]
    _ ≤ 2 * (C_lat * |Real.log (c_r * ratSIdeleNormReal S_f g)| ^ S_f.card) := by
          gcongr
    _ ≤ 2 * (C_lat * (K_r * |Real.log (ratSIdeleNormReal S_f g)|) ^ S_f.card) := by
          gcongr
    _ = C_f * |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card := by
          rw [mul_pow]
          dsimp only [C_f]
          ring

/-- Big-O formulation of the logarithmic upper bound as $\lvert g \rvert_{\mathbb{Q}, S} \to 0^+$:
$\Phi_{\mathbb{Q}, S}(f)(g) = O(\lvert\log \lvert g \rvert_{\mathbb{Q}, S}\rvert^{|S_f|})$ along
the comap of `𝓝[>] (0 : ℝ)` by `ratSIdeleNormReal S_f`. -/
theorem ratAdelicTheta_isBigO_log_pow {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f) :
    (fun g : RatSIdele S_f ↦ ratAdelicTheta S_f f g) =O[
        Filter.comap (ratSIdeleNormReal S_f) (𝓝[>] (0 : ℝ))]
      (fun g : RatSIdele S_f ↦ |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card) := by
  obtain ⟨T₀, hT₀_pos, C_f, _, hbound⟩ := exists_norm_ratAdelicTheta_le_log_pow S_f hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_f, Filter.mem_comap.mpr ⟨Set.Ioo (0 : ℝ) T₀, Ioo_mem_nhdsGT hT₀_pos, ?_⟩⟩
  intro g hg
  change ‖ratAdelicTheta S_f f g‖ ≤ C_f * ‖|Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card‖
  have hnonneg : 0 ≤ |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card :=
    pow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg hnonneg]
  exact hbound g hg.2

/-- **Place-set formulation**: given a finite set $S$ of places of $\mathbb{Q}$ containing the
archimedean place $\infty$ (`Sum.inr Rat.infinitePlace ∈ S`), let $S_f$ be its subset of finite
places; then $|S| - 1 = |S_f|$ and every $f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ satisfies
$\|\Phi_{\mathbb{Q}, S}(f)(g)\| \le C_f \lvert\log \lvert g \rvert_{\mathbb{Q}, S}\rvert^{|S|-1}$
for $\lvert g \rvert_{\mathbb{Q}, S} < T_0$. -/
theorem exists_norm_ratAdelicTheta_le_log_pow_of_places
    (S : Finset (Place ℚ)) (hinf : Sum.inr Rat.infinitePlace ∈ S) :
    let S_f : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
      S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    S_f.card = S.card - 1 ∧
    ∀ {f : RatSAdele S_f → ℂ}, f ∈ RatSSchwartz S_f →
      ∃ T₀ > 0, ∃ C_f > 0, ∀ g : RatSIdele S_f, ratSIdeleNormReal S_f g < T₀ →
        ‖ratAdelicTheta S_f f g‖ ≤ C_f * |Real.log (ratSIdeleNormReal S_f g)| ^ (S.card - 1) := by
  classical
  intro S_f
  have hcard : S_f.card = S.card - 1 := by
    let pInf : Place ℚ := Sum.inr Rat.infinitePlace
    have hdisj : Disjoint (S_f.image (Sum.inl : HeightOneSpectrum (𝓞 ℚ) → Place ℚ)) {pInf} := by
      simp [Finset.disjoint_singleton_right, pInf]
    have hunion : S = S_f.image (Sum.inl : HeightOneSpectrum (𝓞 ℚ) → Place ℚ) ∪ {pInf} := by
      ext p
      cases p with
      | inl v =>
        simp [S_f, pInf]
      | inr w =>
        have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
        subst hw
        simp [pInf, hinf]
    have hsum : S.card = (S_f.image (Sum.inl : HeightOneSpectrum (𝓞 ℚ) → Place ℚ)).card + 1 := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    rw [Finset.card_image_of_injective _ Sum.inl_injective] at hsum
    omega
  refine ⟨hcard, fun hf ↦ ?_⟩
  simpa only [← hcard] using exists_norm_ratAdelicTheta_le_log_pow S_f hf

end AdelicTheta

section IsotypicComponent

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- The $\omega$-isotypic component of the $S$-local adelic theta function: for a continuous
character $\omega : J_{\mathbb{Q}, S}^1 \to \mathbb{C}^\times$,
$$
  \Phi_{\mathbb{Q}, S, \omega}(f)(g) :=
    \int_{h \in J_{\mathbb{Q}, S}^1}
      \Phi_{\mathbb{Q}, S}(f)(g \cdot h)\, \omega(h)^{-1}\, d\mu_1(h),
$$
where $\mu_1$ is the canonical normalized Haar probability measure on $J_{\mathbb{Q}, S}^1$. -/
@[expose] noncomputable def ratAdelicThetaChar (ω : RatSIdeleClassNormOneChar S_f)
    (f : RatSAdele S_f → ℂ) (g : RatSIdele S_f) : ℂ :=
  ∫ h : ratSIdeleClassNormOne S_f,
    ratAdelicThetaClass S_f f ((g : RatSIdeleClassGroup S_f) * h.1) * (((ω h)⁻¹ : ℂˣ) : ℂ)
    ∂(ratSIdeleClassNormOneHaar S_f)

/-- $\Phi_{\mathbb{Q}, S, \omega}(f)$ is invariant under rational $S$-units. -/
theorem ratAdelicThetaChar_mul_sUnit (ω : RatSIdeleClassNormOneChar S_f)
    (f : RatSAdele S_f → ℂ) (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ)
    (g : RatSIdele S_f) :
    ratAdelicThetaChar S_f ω f (ratSUnitEmbed S_f u * g) = ratAdelicThetaChar S_f ω f g := by
  unfold ratAdelicThetaChar
  have hmk : ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSIdeleClassGroup S_f) =
      (g : RatSIdeleClassGroup S_f) := by
    rw [QuotientGroup.eq]
    refine ⟨u⁻¹, ?_⟩
    simp [map_inv, mul_comm]
  rw [hmk]

/-- The $\omega$-isotypic adelic theta function descends to $J_{\mathbb{Q}, S}$. -/
@[expose] noncomputable def ratAdelicThetaCharClass (ω : RatSIdeleClassNormOneChar S_f)
    (f : RatSAdele S_f → ℂ) (c : RatSIdeleClassGroup S_f) : ℂ :=
  ∫ h : ratSIdeleClassNormOne S_f,
    ratAdelicThetaClass S_f f (c * h.1) * (((ω h)⁻¹ : ℂˣ) : ℂ)
    ∂(ratSIdeleClassNormOneHaar S_f)

@[simp]
theorem ratAdelicThetaCharClass_mk (ω : RatSIdeleClassNormOneChar S_f)
    (f : RatSAdele S_f → ℂ) (g : RatSIdele S_f) :
    ratAdelicThetaCharClass S_f ω f (g : RatSIdeleClassGroup S_f) =
      ratAdelicThetaChar S_f ω f g := rfl

/-- **$\omega$-equivariance**: multiplying by $h_0 \in J_{\mathbb{Q}, S}^1$ scales
$\Phi_{\mathbb{Q}, S, \omega}(f)$ by $\omega(h_0)$. -/
theorem ratAdelicThetaCharClass_mul_normOne (ω : RatSIdeleClassNormOneChar S_f)
    (f : RatSAdele S_f → ℂ) (c : RatSIdeleClassGroup S_f) (h₀ : ratSIdeleClassNormOne S_f) :
    ratAdelicThetaCharClass S_f ω f (c * h₀.1) =
      ((ω h₀ : ℂˣ) : ℂ) * ratAdelicThetaCharClass S_f ω f c := by
  unfold ratAdelicThetaCharClass
  have hshift := integral_mul_right_eq_self
    (μ := ratSIdeleClassNormOneHaar S_f)
    (fun h : ratSIdeleClassNormOne S_f ↦
      ratAdelicThetaClass S_f f (c * h.1) * (((ω h)⁻¹ : ℂˣ) : ℂ)) h₀
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hmul_val : (h * h₀).1 = h.1 * h₀.1 := rfl
  have hchar : (((ω (h * h₀))⁻¹ : ℂˣ) : ℂ) = (((ω h)⁻¹ : ℂˣ) : ℂ) * (((ω h₀)⁻¹ : ℂˣ) : ℂ) := by
    rw [map_mul, mul_inv, Units.val_mul, mul_comm]
  have hcancel : ((ω h₀ : ℂˣ) : ℂ) * (((ω h₀)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hmul_val, hchar]
  have hcomm : c * (h.1 * h₀.1) = c * h₀.1 * h.1 := by
    rw [mul_assoc, mul_comm h.1 h₀.1, ← mul_assoc]
  rw [hcomm]
  calc ratAdelicThetaClass S_f f (c * h₀.1 * h.1) * (((ω h)⁻¹ : ℂˣ) : ℂ)
      = ratAdelicThetaClass S_f f (c * h₀.1 * h.1) * (((ω h)⁻¹ : ℂˣ) : ℂ) *
          (((ω h₀ : ℂˣ) : ℂ) * (((ω h₀)⁻¹ : ℂˣ) : ℂ)) := by rw [hcancel, mul_one]
    _ = ((ω h₀ : ℂˣ) : ℂ) *
          (ratAdelicThetaClass S_f f (c * h₀.1 * h.1) *
            ((((ω h)⁻¹ : ℂˣ) : ℂ) * (((ω h₀)⁻¹ : ℂˣ) : ℂ))) := by ring

/-- **Main logarithmic upper bound for $\Phi_{\mathbb{Q}, S, \omega}(f)$**: for every finite set
$S_f$ of finite places of $\mathbb{Q}$ and every $f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$,
there exist $T_0, C_f > 0$ (independent of the character $\omega$) such that for every continuous
character $\omega : J_{\mathbb{Q}, S}^1 \to \mathbb{C}^\times$ and every
$g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$ with $\lvert g \rvert_{\mathbb{Q}, S} < T_0$,
$$
  \left\|\Phi_{\mathbb{Q}, S, \omega}(f)(g)\right\|
    \le C_f \left\lvert\log \lvert g \rvert_{\mathbb{Q}, S}\right\rvert^{|S_f|}.
$$ -/
theorem exists_norm_ratAdelicThetaChar_le_log_pow {f : RatSAdele S_f → ℂ}
    (hf : f ∈ RatSSchwartz S_f) :
    ∃ T₀ > 0, ∃ C_f > 0, ∀ (ω : RatSIdeleClassNormOneChar S_f) (g : RatSIdele S_f),
      ratSIdeleNormReal S_f g < T₀ →
      ‖ratAdelicThetaChar S_f ω f g‖ ≤ C_f * |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card := by
  obtain ⟨T₀, hT₀_pos, C_f, hC_f_pos, hbound⟩ := exists_norm_ratAdelicTheta_le_log_pow S_f hf
  refine ⟨T₀, hT₀_pos, C_f, hC_f_pos, fun ω g hg_lt ↦ ?_⟩
  unfold ratAdelicThetaChar
  have hpointwise : ∀ h : ratSIdeleClassNormOne S_f,
      ‖ratAdelicThetaClass S_f f ((g : RatSIdeleClassGroup S_f) * h.1) *
        (((ω h)⁻¹ : ℂˣ) : ℂ)‖ ≤ C_f * |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card := by
    intro h
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective ((g : RatSIdeleClassGroup S_f) * h.1)
    have hnorm_eq : ratSIdeleNormReal S_f g' = ratSIdeleNormReal S_f g := by
      have h1 : ratSIdeleClassNorm S_f (g' : RatSIdeleClassGroup S_f) =
          ratSIdeleClassNorm S_f (g : RatSIdeleClassGroup S_f) := by
        rw [hg', map_mul, show ratSIdeleClassNorm S_f h.1 = 1 from h.2, mul_one]
      rw [ratSIdeleClassNorm_mk, ratSIdeleClassNorm_mk] at h1
      simpa [coe_ratSIdeleNorm] using congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) h1
    have hchar1 : ‖(((ω h)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
      have hinv : (((ω h)⁻¹ : ℂˣ) : ℂ) = ((ω h⁻¹ : ℂˣ) : ℂ) := by
        rw [map_inv]
      rw [hinv]
      exact norm_apply_eq_one_of_ratSIdeleClassNormOneChar S_f ω h⁻¹
    rw [norm_mul, hchar1, mul_one, ← hg', ratAdelicThetaClass_mk, ← hnorm_eq]
    exact hbound g' (hnorm_eq.symm ▸ hg_lt)
  have hle := norm_integral_le_of_norm_le_const (μ := ratSIdeleClassNormOneHaar S_f)
    (C := C_f * |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card)
    (Filter.Eventually.of_forall hpointwise)
  have hprob : (ratSIdeleClassNormOneHaar S_f).real Set.univ = 1 := by
    simp [Measure.real]
  rw [hprob, mul_one] at hle
  exact hle

/-- Big-O formulation of the logarithmic upper bound for $\Phi_{\mathbb{Q}, S, \omega}(f)$ as
$\lvert g \rvert_{\mathbb{Q}, S} \to 0^+$. -/
theorem ratAdelicThetaChar_isBigO_log_pow (ω : RatSIdeleClassNormOneChar S_f)
    {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f) :
    (fun g : RatSIdele S_f ↦ ratAdelicThetaChar S_f ω f g) =O[
        Filter.comap (ratSIdeleNormReal S_f) (𝓝[>] (0 : ℝ))]
      (fun g : RatSIdele S_f ↦ |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card) := by
  obtain ⟨T₀, hT₀_pos, C_f, _, hbound⟩ := exists_norm_ratAdelicThetaChar_le_log_pow S_f hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_f, Filter.mem_comap.mpr ⟨Set.Ioo (0 : ℝ) T₀, Ioo_mem_nhdsGT hT₀_pos, ?_⟩⟩
  intro g hg
  change ‖ratAdelicThetaChar S_f ω f g‖ ≤ C_f * ‖|Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card‖
  have hnonneg : 0 ≤ |Real.log (ratSIdeleNormReal S_f g)| ^ S_f.card :=
    pow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg hnonneg]
  exact hbound ω g hg.2

end IsotypicComponent

section NonVacuityWitnesses

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- The standard $S$-local Gaussian test function
$f_0(x_\infty, x_f) = \exp(-\pi x_\infty^2) \cdot \mathbf{1}_{\prod_{v \in S_f} \mathbb{Z}_v}(x_f)$
on $\mathbb{A}_{\mathbb{Q}, S}$. -/
@[expose] noncomputable def ratStandardGaussian : RatSAdele S_f → ℂ :=
  ratSSchwartzPureTensor S_f
    (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))
    ((Set.univ.pi fun v : S_f ↦
      (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ))).indicator (fun _ ↦ (1 : ℂ)))

/-- The standard $S$-local Gaussian lies in $\mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ for every
finite set $S_f$ of finite places of $\mathbb{Q}$. -/
theorem ratStandardGaussian_mem : ratStandardGaussian S_f ∈ RatSSchwartz S_f := by
  refine ratSSchwartzPureTensor_mem S_f ?_
  let Ofin : Set (RatSFiniteAdele S_f) :=
    Set.univ.pi fun v : S_f ↦ (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ))
  have hcomp : IsCompact Ofin := by
    refine isCompact_univ_pi fun v ↦ ?_
    have hrange :
        Set.range ((↑) : v.1.adicCompletionIntegers ℚ → v.1.adicCompletion ℚ) =
          (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ)) :=
      Subtype.range_coe
    rw [← hrange]
    exact isCompact_range continuous_subtype_val
  have hopen : IsOpen Ofin := by
    refine isOpen_set_pi Set.finite_univ fun v _ ↦ ?_
    exact Valued.isOpen_valuationSubring (v.1.adicCompletion ℚ)
  exact TauCeti.localSchwartz_indicator_isCompact_isOpen hcomp hopen (1 : ℂ)

/-- Non-vacuity witness: for every finite set $S_f$ of finite places of $\mathbb{Q}$ and every
$S$-local idele $g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$, the real part of
$\Phi_{\mathbb{Q}, S}(f_0)(g)$ is bounded below by $\exp(-\pi |g|_{\mathbb{Q}, S}^2) > 0$. -/
theorem exp_neg_pi_mul_sq_le_re_ratAdelicTheta_standardGaussian (g : RatSIdele S_f) :
    Real.exp (-Real.pi * (ratSIdeleNormReal S_f g) ^ 2) ≤
      (ratAdelicTheta S_f (ratStandardGaussian S_f) g).re := by
  obtain ⟨u₀, hu₀_inf, hu₀_fin⟩ := exists_sUnit_mul_canonical S_f g
  set w : RatSIdele S_f := ratSUnitEmbed S_f u₀ * g
  rw [← ratAdelicTheta_mul_sUnit S_f (ratStandardGaussian S_f) u₀ g]
  have hsum := summable_ratAdelicTheta_term S_f (ratStandardGaussian_mem S_f) w
  unfold ratAdelicTheta
  rw [Complex.re_tsum hsum]
  have hre_nonneg : ∀ u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
      0 ≤ (ratStandardGaussian S_f
        ((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f)).re := by
    intro u
    rw [ratStandardGaussian, ratSSchwartzPureTensor_apply]
    set r : ℝ := ‖ratRealEquiv ((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f).1‖
    have hgauss :
        (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ))
          (by simpa using Real.pi_pos) (ratRealEquiv ((ratSUnitEmbed S_f u * w : RatSIdele S_f) :
            RatSAdele S_f).1)) =
          ((Real.exp (-Real.pi * r ^ 2) : ℝ) : ℂ) := by
      rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]
      push_cast
      rfl
    rw [hgauss]
    by_cases hmem : ((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f).2 ∈
        Set.univ.pi fun v : S_f ↦
          (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ))
    · rw [Set.indicator_of_mem hmem, mul_one, Complex.ofReal_re]
      exact (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hmem, mul_zero, Complex.zero_re]
  have h1_val :
      (ratStandardGaussian S_f
        ((ratSUnitEmbed S_f 1 * w : RatSIdele S_f) : RatSAdele S_f)).re =
        Real.exp (-Real.pi * (ratSIdeleNormReal S_f g) ^ 2) := by
    rw [ratStandardGaussian, ratSSchwartzPureTensor_apply]
    have hmem1 : ((ratSUnitEmbed S_f 1 * w : RatSIdele S_f) : RatSAdele S_f).2 ∈
        Set.univ.pi fun v : S_f ↦
          (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ)) := by
      intro v _
      simp only [map_one, one_mul, SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]
      have hnorm : ‖(w : RatSAdele S_f).2 v‖ = 1 := hu₀_fin v
      have hx0 : (w : RatSAdele S_f).2 v ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hpow := norm_adicCompletion_rat_eq_natGenerator_zpow v.1 hx0
      rw [hnorm] at hpow
      have hp : (1 : ℝ) < (natGenerator v.1 : ℕ) := by
        exact_mod_cast (prime_natGenerator v.1).one_lt
      have hlog0 : WithZero.log (Valued.v ((w : RatSAdele S_f).2 v)) = 0 := by
        have hpow' : ((natGenerator v.1 : ℕ) : ℝ) ^ (0 : ℤ) =
            ((natGenerator v.1 : ℕ) : ℝ) ^ WithZero.log (Valued.v ((w : RatSAdele S_f).2 v)) := by
          simpa only [zpow_zero] using hpow
        exact ((zpow_right_strictMono₀ hp).injective hpow').symm
      have hv_ne : Valued.v ((w : RatSAdele S_f).2 v) ≠ 0 :=
        (Valuation.ne_zero_iff Valued.v).mpr hx0
      have hv_eq : Valued.v ((w : RatSAdele S_f).2 v) = 1 := by
        rw [← WithZero.exp_log hv_ne, hlog0, WithZero.exp_zero]
      exact hv_eq.le
    rw [Set.indicator_of_mem hmem1, mul_one, SchwartzMap.gaussian_apply]
    have hinf : ratRealEquiv ((ratSUnitEmbed S_f 1 * w : RatSIdele S_f) : RatSAdele S_f).1 =
        ratSIdeleNormReal S_f g := by
      simpa only [map_one, one_mul] using hu₀_inf
    rw [hinf, Real.norm_of_nonneg (ratSIdeleNormReal_pos S_f g).le]
    have hexp :
        Complex.exp (-↑Real.pi * ((ratSIdeleNormReal S_f g : ℝ) : ℂ) ^ 2) =
          ((Real.exp (-Real.pi * (ratSIdeleNormReal S_f g) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hexp, Complex.ofReal_re]
  have hsum_re : Summable fun u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↦
      (ratStandardGaussian S_f ((ratSUnitEmbed S_f u * w : RatSIdele S_f) : RatSAdele S_f)).re :=
    Complex.reCLM.summable hsum
  rw [← h1_val]
  exact hsum_re.le_tsum 1 fun u _ ↦ hre_nonneg u

/-- Non-vacuity witness: for every finite set $S_f$ of finite places of $\mathbb{Q}$, the
$S$-local adelic theta function of the standard Gaussian at $g = 1$ has strictly positive real
part (in particular $\Phi_{\mathbb{Q}, S}(f_0)(1) \ne 0$). -/
theorem ratAdelicTheta_standardGaussian_one_re_pos :
    0 < (ratAdelicTheta S_f (ratStandardGaussian S_f) 1).re :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_pi_mul_sq_le_re_ratAdelicTheta_standardGaussian S_f 1)

/-- In particular, $\Phi_{\mathbb{Q}, S}(f_0)(1) \ne 0$ for every finite set $S_f$ of finite
places of $\mathbb{Q}$. -/
theorem ratAdelicTheta_standardGaussian_one_ne_zero :
    ratAdelicTheta S_f (ratStandardGaussian S_f) 1 ≠ 0 := fun h0 ↦ by
  have hpos := ratAdelicTheta_standardGaussian_one_re_pos S_f
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness for the $\omega$-isotypic component: for every finite set $S_f$ of finite
places of $\mathbb{Q}$ and the trivial character $\omega = 1$ on $J_{\mathbb{Q}, S}^1$,
$\Phi_{\mathbb{Q}, S, 1}(f_0)(1)$ has strictly positive real part (hence is nonzero). -/
theorem ratAdelicThetaChar_one_standardGaussian_one_ne_zero :
    ratAdelicThetaChar S_f 1 (ratStandardGaussian S_f) 1 ≠ 0 := by
  have hpos : 0 < (ratAdelicThetaChar S_f 1 (ratStandardGaussian S_f) 1).re := by
    unfold ratAdelicThetaChar
    have hsimp : (fun h : ratSIdeleClassNormOne S_f ↦
        ratAdelicThetaClass S_f (ratStandardGaussian S_f)
          (((1 : RatSIdele S_f) : RatSIdeleClassGroup S_f) * h.1) *
          (((((1 : RatSIdeleClassNormOneChar S_f) h)⁻¹ : ℂˣ) : ℂ))) =
        fun h : ratSIdeleClassNormOne S_f ↦
          ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1 := by
      funext h
      have h1c : ((1 : RatSIdele S_f) : RatSIdeleClassGroup S_f) = 1 := QuotientGroup.mk_one _
      have h1ω : (1 : RatSIdeleClassNormOneChar S_f) h = 1 := rfl
      rw [h1c, one_mul, h1ω, inv_one, Units.val_one, mul_one]
    rw [hsimp]
    have hcont : Continuous fun h : ratSIdeleClassNormOne S_f ↦
        ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1 :=
      (continuous_ratAdelicThetaClass S_f (ratStandardGaussian_mem S_f)).comp continuous_subtype_val
    have hint : Integrable (fun h : ratSIdeleClassNormOne S_f ↦
        ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1)
        (ratSIdeleClassNormOneHaar S_f) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre_eq :
        (∫ h : ratSIdeleClassNormOne S_f,
          ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1
          ∂(ratSIdeleClassNormOneHaar S_f)).re =
        ∫ h : ratSIdeleClassNormOne S_f,
          (ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1).re
          ∂(ratSIdeleClassNormOneHaar S_f) :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre_eq]
    have hlower : ∀ h : ratSIdeleClassNormOne S_f,
        Real.exp (-Real.pi) ≤
          (ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1).re := by
      intro h
      obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective h.1
      have hnorm : ratSIdeleNormReal S_f g' = 1 := by
        have h1 : ratSIdeleClassNorm S_f (g' : RatSIdeleClassGroup S_f) = 1 := by
          rw [hg']
          exact h.2
        rw [ratSIdeleClassNorm_mk] at h1
        rw [← coe_ratSIdeleNorm, h1]
        rfl
      rw [← hg', ratAdelicThetaClass_mk]
      simpa [hnorm] using exp_neg_pi_mul_sq_le_re_ratAdelicTheta_standardGaussian S_f g'
    have hint_re : Integrable (fun h : ratSIdeleClassNormOne S_f ↦
        (ratAdelicThetaClass S_f (ratStandardGaussian S_f) h.1).re)
        (ratSIdeleClassNormOneHaar S_f) :=
      Complex.reCLM.integrable_comp hint
    have hle := integral_mono (integrable_const (Real.exp (-Real.pi))) hint_re hlower
    rw [integral_const] at hle
    have hprob : (ratSIdeleClassNormOneHaar S_f).real Set.univ = 1 := by simp [Measure.real]
    rw [hprob, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end NonVacuityWitnesses

end NumberField.AdelicTheta
