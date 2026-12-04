/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.PicardLefschetz
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.SymplecticTransvection
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.BorelDwork

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deligne's Symplectic Moment-Method Purity Engine

Algebraic and analytic core of Deligne's even-moment purity engine (*La conjecture de Weil. I*,
§§5–6), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. Kazhdan–Margulis Lie-algebra and group-level symplectic generation & Deligne Weil I Sec. 3
   coinvariant scalar weight on `(E^{⊗ 2k})_{Sp}`.
2. Rational Vivanti–Pringsheim positivity, even-moment Euler products, and `2k`-th moment bounds.
3. Rankin–Selberg `2k → ∞` limit, symplectic self-duality pairing, and exact weight-`w` purity.
4. Concrete `Sp₂(ℂ)` realization and drop-one sharpness refutations.

## References
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS **43** (1974), 273–307.
* D. A. Kazhdan and G. A. Margulis, *Mat. Sb.* **75** (1968); cf. *Weil I* (5.10)–(5.11).
* N. M. Katz, *SGA 7 II*, Exp. XVIII, LNM **340**, Springer, 1973, 254–327.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford Univ. Press, 1939, §7.21.
-/

public noncomputable section

open LinearMap (BilinForm)
open NumberTheory.GaloisRepresentations.SymplecticTransvection
open NumberTheory.GaloisRepresentations.PicardLefschetz
open scoped BigOperators TensorProduct Topology

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity

universe u v

/-! ### 1. Kazhdan–Margulis Symplectic Generation and Deligne Weil I Sec. 3 -/

section SymplecticLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type u} {E : Type v} [Field K] [AddCommGroup E] [Module K E]

/-- Symplectic Lie subalgebra $\mathfrak{sp}(E, \omega) \le \mathfrak{gl}(E)$. -/
@[expose] def spLieSubalgebra (ω : BilinForm K E) : LieSubalgebra K (Module.End K E) :=
  skewAdjointLieSubalgebra ω

/-- Membership in `spLieSubalgebra ω` is $\omega(Xu, v) + \omega(u, Xv) = 0$. -/
theorem mem_spLieSubalgebra_iff {ω : BilinForm K E} {X : Module.End K E} :
    X ∈ spLieSubalgebra ω ↔ ∀ u v : E, ω (X u) v + ω u (X v) = 0 := by
  change X ∈ ω.skewAdjointSubmodule ↔ _; rw [LinearMap.mem_skewAdjointSubmodule]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · have huv := h u v; rw [Pi.neg_apply, ω.neg_right] at huv; exact add_eq_zero_iff_eq_neg.mpr huv
  · rw [Pi.neg_apply, ω.neg_right]; exact eq_neg_of_add_eq_zero_left (h u v)

/-- Rank-one nilpotent infinitesimal transvection $N_\delta(x) = \omega(x, \delta) \delta$. -/
@[expose] def infinitesimalTransvection (ω : BilinForm K E) (δ : E) : Module.End K E :=
  symplecticPLVariation ω δ 1

/-- Pointwise evaluation of `infinitesimalTransvection`. -/
@[simp] theorem infinitesimalTransvection_apply (ω : BilinForm K E) (δ x : E) :
    infinitesimalTransvection ω δ x = ω x δ • δ :=
  symplecticPLVariation_apply ω δ 1 x ▸ one_smul K _

/-- When $\omega$ is alternating, $N_\delta^2 = 0$. -/
theorem infinitesimalTransvection_sq_eq_zero {ω : BilinForm K E} (hAlt : ω.IsAlt) (δ : E) :
    infinitesimalTransvection ω δ ^ 2 = 0 := by
  rw [sq, Module.End.mul_eq_comp]; exact symplecticPLVariation_comp_eq_zero ω hAlt δ 1 1

/-- For an alternating form $\omega$, every $N_\delta$ lies in $\mathfrak{sp}(E, \omega)$. -/
theorem infinitesimalTransvection_mem_spLieSubalgebra {ω : BilinForm K E} (hAlt : ω.IsAlt)
    (δ : E) : infinitesimalTransvection ω δ ∈ spLieSubalgebra ω :=
  mem_spLieSubalgebra_iff.mpr fun u v ↦ by
    simp only [infinitesimalTransvection_apply, ω.smul_left, ω.smul_right]
    rw [← hAlt.neg_eq v δ]; ring

/-- Polarized rank-two symplectic endomorphism $P_{u, v} = N_{u + v} - N_u - N_v$. -/
@[expose] def polarizedTransvection (ω : BilinForm K E) (u v : E) : Module.End K E :=
  infinitesimalTransvection ω (u + v) - infinitesimalTransvection ω u -
    infinitesimalTransvection ω v

/-- Pointwise evaluation of `polarizedTransvection`. -/
@[simp] theorem polarizedTransvection_apply (ω : BilinForm K E) (u v x : E) :
    polarizedTransvection ω u v x = ω x u • v + ω x v • u := by
  simp only [polarizedTransvection, LinearMap.sub_apply, infinitesimalTransvection_apply,
    ω.add_right, add_smul, smul_add]; abel

/-- Every polarized transvection $P_{u, v}$ lies in $\mathfrak{sp}(E, \omega)$. -/
theorem polarizedTransvection_mem_spLieSubalgebra {ω : BilinForm K E} (hAlt : ω.IsAlt) (u v : E) :
    polarizedTransvection ω u v ∈ spLieSubalgebra ω :=
  (spLieSubalgebra ω).sub_mem ((spLieSubalgebra ω).sub_mem
    (infinitesimalTransvection_mem_spLieSubalgebra hAlt (u + v))
    (infinitesimalTransvection_mem_spLieSubalgebra hAlt u))
    (infinitesimalTransvection_mem_spLieSubalgebra hAlt v)

/-- Lie bracket of infinitesimal transvections: $[N_u, N_v] = -\omega(u, v) P_{u, v}$. -/
theorem lie_infinitesimalTransvection {ω : BilinForm K E} (hAlt : ω.IsAlt) (u v : E) :
    ⁅infinitesimalTransvection ω u, infinitesimalTransvection ω v⁆ =
      -(ω u v) • polarizedTransvection ω u v := by
  ext x
  change infinitesimalTransvection ω u (infinitesimalTransvection ω v x) -
      infinitesimalTransvection ω v (infinitesimalTransvection ω u x) = _
  simp only [infinitesimalTransvection_apply, polarizedTransvection_apply, LinearMap.smul_apply,
    ω.smul_left, ← mul_smul, smul_add, neg_mul]
  rw [← hAlt.neg_eq u v, show ω x v * -ω u v = -(ω u v * ω x v) by ring,
    show ω x u * ω u v = ω u v * ω x u by ring, neg_smul, sub_eq_add_neg, add_comm, neg_smul]

/-- For an irreducible $G \le \mathrm{Sp}(E, \omega)$ and $\delta \ne 0$, the orbit
$\{g(\delta) \mid g \in G\}$ spans $E$. -/
theorem span_orbit_eq_top_of_actsIrreducibly {ω : BilinForm K E}
    {G : Subgroup (SymplecticAut ω)} (hIrr : ActsIrreducibly G) {δ : E} (hδ : δ ≠ 0) :
    Submodule.span K {v : E | ∃ g ∈ G, ((g : SymplecticAut ω) : E ≃ₗ[K] E) δ = v} = ⊤ := by
  let W := Submodule.span K {v : E | ∃ g ∈ G, ((g : SymplecticAut ω) : E ≃ₗ[K] E) δ = v}
  have hW_inv : ∀ g ∈ G, W.map (g : E ≃ₗ[K] E).toLinearMap ≤ W := fun g hg ↦ by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨g * h, G.mul_mem hg hh, rfl⟩
  exact (hIrr.2 W hW_inv).resolve_left fun hbot ↦
    hδ ((Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span ⟨1, G.one_mem, rfl⟩))

/-- If $S$ spans $E$ over char $0$ and $(E, \omega)$ is finite-dimensional nondegenerate
alternating, then $\{P_{u, v} \mid u, v \in S\}$ spans $\mathfrak{sp}(E, \omega)$. -/
theorem span_polarizedTransvection_eq_spLieSubalgebra [CharZero K] [FiniteDimensional K E]
    {ω : BilinForm K E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) {S : Set E}
    (hSpan : Submodule.span K S = ⊤) :
    Submodule.span K {X : Module.End K E | ∃ u ∈ S, ∃ v ∈ S, X = polarizedTransvection ω u v} =
      (spLieSubalgebra ω).toSubmodule := by
  let P := Submodule.span K
    {X : Module.End K E | ∃ u ∈ S, ∃ v ∈ S, X = polarizedTransvection ω u v}
  apply le_antisymm
  · rw [Submodule.span_le]; rintro X ⟨u, _, v, _, rfl⟩
    exact polarizedTransvection_mem_spLieSubalgebra hAlt u v
  · have hPol_add : ∀ u a b : E, polarizedTransvection ω u (a + b) =
        polarizedTransvection ω u a + polarizedTransvection ω u b := fun u a b ↦ by
      ext x; simp only [polarizedTransvection_apply, LinearMap.add_apply, ω.add_right, smul_add,
        add_smul]; abel
    have hPol_smul : ∀ (c : K) (u a : E), polarizedTransvection ω u (c • a) =
        c • polarizedTransvection ω u a := fun c u a ↦ by
      ext x; simp only [polarizedTransvection_apply, LinearMap.smul_apply, ω.smul_right, smul_add,
        smul_smul, mul_comm]
    have hPol_comm : ∀ u v : E, polarizedTransvection ω u v = polarizedTransvection ω v u :=
      fun u v ↦ by ext x; simp only [polarizedTransvection_apply, add_comm]
    have hPol_zero : ∀ u : E, polarizedTransvection ω u 0 = 0 := fun u ↦ by ext x; simp
    have hright : ∀ u ∈ S, ∀ v : E, polarizedTransvection ω u v ∈ P := fun u hu v ↦
      Submodule.span_induction (p := fun w _ ↦ polarizedTransvection ω u w ∈ P)
        (fun s hs ↦ Submodule.subset_span ⟨u, hu, s, hs, rfl⟩) (by rw [hPol_zero]; exact P.zero_mem)
        (fun a b _ _ ha hb ↦ by rw [hPol_add]; exact P.add_mem ha hb)
        (fun c a _ ha ↦ by rw [hPol_smul]; exact P.smul_mem c ha) (hSpan ▸ Submodule.mem_top)
    have hP_all : ∀ u v : E, polarizedTransvection ω u v ∈ P := fun u v ↦
      Submodule.span_induction (p := fun w _ ↦ polarizedTransvection ω w v ∈ P)
        (fun s hs ↦ hright s hs v) (by rw [hPol_comm, hPol_zero]; exact P.zero_mem)
        (fun a b _ _ ha hb ↦ by
          rw [hPol_comm, hPol_add, hPol_comm v a, hPol_comm v b]; exact P.add_mem ha hb)
        (fun c a _ ha ↦ by rw [hPol_comm, hPol_smul, hPol_comm]; exact P.smul_mem c ha)
        (hSpan ▸ Submodule.mem_top)
    intro X hX
    have hsymm : ∀ u v : E, ω (X u) v = ω (X v) u := fun u v ↦ by
      have h1 := mem_spLieSubalgebra_iff.mp hX u v
      rw [(hAlt.neg_eq (X v) u).symm] at h1
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)
    let b := Module.finBasis K E; let b' := ω.dualBasis hNondeg b
    have hrecon : X = (-(2 : K)⁻¹) • ∑ i, ∑ j, ω (X (b' i)) (b' j) •
        polarizedTransvection ω (b i) (b j) := b'.ext fun k ↦ by
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, polarizedTransvection_apply]
      have hpair : ∀ i, ω (b' k) (b i) = if i = k then 1 else 0 :=
        fun i ↦ ω.apply_dualBasis_left hNondeg b k i
      have hsum_eval : (∑ i, ∑ j, ω (X (b' i)) (b' j) • (ω (b' k) (b i) • b j +
          ω (b' k) (b j) • b i)) = (2 : K) • ∑ j, ω (X (b' k)) (b' j) • b j := by
        simp_rw [smul_add, Finset.sum_add_distrib]
        rw [show (∑ i, ∑ j, ω (X (b' i)) (b' j) • (ω (b' k) (b i) • b j)) =
            ∑ j, ω (X (b' k)) (b' j) • b j by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hpair],
          show (∑ i, ∑ j, ω (X (b' i)) (b' j) • (ω (b' k) (b j) • b i)) =
            ∑ i, ω (X (b' k)) (b' i) • b i from
              Finset.sum_congr rfl fun i _ ↦ by simp [hpair, hsymm (b' i) (b' k)], two_smul]
      rw [hsum_eval, smul_smul, neg_mul, inv_mul_cancel₀ two_ne_zero, neg_one_smul]
      have hexp : ∀ v : E, ∑ j, ω v (b' j) • b j = -v := fun v ↦ by
        conv_rhs => rw [← b.sum_repr v]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoord : ω v (b' j) = -(b.repr v j) := by
          conv_lhs => rw [← b.sum_repr v]
          rw [map_sum]
          have ht : ∀ l, b.repr v l * ω (b l) (b' j) = if l = j then -(b.repr v j) else 0 :=
            fun l ↦ by
              rw [← hAlt.neg_eq (b' j) (b l), ω.apply_dualBasis_left hNondeg b j l]
              split_ifs with hlj <;> [rw [hlj]; skip] <;> ring
          simp [ht]
        rw [hcoord, neg_smul]
      rw [hexp (X (b' k)), neg_neg]
    exact hrecon ▸ P.smul_mem _ (P.sum_mem fun i _ ↦ P.sum_mem fun j _ ↦
      P.smul_mem _ (hP_all (b i) (b j)))

/-- Corollary: polarized transvections along the orbit of $\delta \ne 0$ under an irreducible
subgroup $G \le \mathrm{Sp}(E, \omega)$ span $\mathfrak{sp}(E, \omega)$. -/
theorem span_polarizedTransvection_orbit_eq_spLieSubalgebra [CharZero K] [FiniteDimensional K E]
    {ω : BilinForm K E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate)
    {G : Subgroup (SymplecticAut ω)} (hIrr : ActsIrreducibly G) {δ : E} (hδ : δ ≠ 0) :
    Submodule.span K {X : Module.End K E |
        ∃ g₁ ∈ G, ∃ g₂ ∈ G, X = polarizedTransvection ω
          (((g₁ : SymplecticAut ω) : E ≃ₗ[K] E) δ) (((g₂ : SymplecticAut ω) : E ≃ₗ[K] E) δ)} =
      (spLieSubalgebra ω).toSubmodule := by
  convert span_polarizedTransvection_eq_spLieSubalgebra hAlt hNondeg
    (span_orbit_eq_top_of_actsIrreducibly hIrr hδ) using 2
  ext X
  exact ⟨fun ⟨g₁, hg₁, g₂, hg₂, h⟩ ↦ ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, h⟩,
    fun ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, h⟩ ↦ ⟨g₁, hg₁, g₂, hg₂, h⟩⟩

end SymplecticLieAlgebra

section KazhdanMargulisGroup

variable {K : Type u} {E : Type v} [Field K] [AddCommGroup E] [Module K E]

/-- Transvection root vectors of $H \le \mathrm{Sp}(E, \omega)$: all $v \in E$ with
$\{T_{v, c} \mid c \in K\} \subseteq H$. -/
@[expose] def transvectionRoots (ω : BilinForm K E) (hAlt : ω.IsAlt)
    (H : Subgroup (SymplecticAut ω)) : Set E :=
  {v : E | ∀ c : K, spTransvection ω hAlt v c ∈ H}

/-- **Parallelogram Transvection Identity**: for $\omega(a, b) = 0$,
$T_{a + b, t} T_{a - b, t} T_{b, -2t} = T_{a, 2t}$. -/
theorem spTransvection_parallelogram {ω : BilinForm K E} (hAlt : ω.IsAlt) {a b : E}
    (hab : ω a b = 0) (t : K) :
    spTransvection ω hAlt (a + b) t * spTransvection ω hAlt (a - b) t *
      spTransvection ω hAlt b (-(2 * t)) = spTransvection ω hAlt a (2 * t) := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  change ((spTransvection ω hAlt (a + b) t : SymplecticAut ω) : E ≃ₗ[K] E)
      (((spTransvection ω hAlt (a - b) t : SymplecticAut ω) : E ≃ₗ[K] E)
        (((spTransvection ω hAlt b (-(2 * t)) : SymplecticAut ω) : E ≃ₗ[K] E) x)) =
    x + (2 * t) • (ω x a • a)
  simp only [spTransvection_apply, ω.add_left, ω.sub_left, ω.add_right, ω.sub_right, ω.smul_left,
    hAlt.self_eq_zero, hab, hAlt.isRefl a b hab, mul_zero, add_zero, sub_zero, smul_add, smul_sub,
    sub_smul, add_smul, smul_smul]; module

private theorem smul_mem_transvectionRoots {ω : BilinForm K E} {hAlt : ω.IsAlt}
    {H : Subgroup (SymplecticAut ω)} {v : E} (hv : v ∈ transvectionRoots ω hAlt H) (a : K) :
    a • v ∈ transvectionRoots ω hAlt H := fun c ↦ by
  rw [spTransvection_smul_vec]; exact hv (c * a ^ 2)

private theorem map_mem_transvectionRoots {ω : BilinForm K E} {hAlt : ω.IsAlt}
    {H : Subgroup (SymplecticAut ω)} {g : SymplecticAut ω} (hg : g ∈ H) {v : E}
    (hv : v ∈ transvectionRoots ω hAlt H) :
    ((g : SymplecticAut ω) : E ≃ₗ[K] E) v ∈ transvectionRoots ω hAlt H := fun c ↦ by
  rw [← conj_spTransvection]; exact H.mul_mem (H.mul_mem hg (hv c)) (H.inv_mem hg)

/-- Direct non-orthogonal root sum: if $u, v \in R(H)$ and $\omega(u, v) \ne 0$, then
$u + v \in R(H)$. -/
theorem add_mem_transvectionRoots_of_apply_ne_zero {ω : BilinForm K E} {hAlt : ω.IsAlt}
    {H : Subgroup (SymplecticAut ω)} {u v : E} (hu : u ∈ transvectionRoots ω hAlt H)
    (hv : v ∈ transvectionRoots ω hAlt H) (huv : ω u v ≠ 0) :
    u + v ∈ transvectionRoots ω hAlt H := by
  have hvu : ω v u ≠ 0 := fun h0 ↦ huv (hAlt.isRefl v u h0)
  have hmap : ((spTransvection ω hAlt u (ω v u)⁻¹ : SymplecticAut ω) : E ≃ₗ[K] E) v = u + v := by
    rw [spTransvection_apply, ← mul_smul, inv_mul_cancel₀ hvu, one_smul, add_comm]
  rw [← hmap]; exact map_mem_transvectionRoots (hu (ω v u)⁻¹) hv

/-- Two-step bridged root sum: if $u, v, w \in R(H)$ with $\omega(u, w) \ne 0$ and
$\omega(v, w) \ne 0$, then $u + v \in R(H)$. -/
theorem add_mem_transvectionRoots_of_bridge [CharZero K] {ω : BilinForm K E} {hAlt : ω.IsAlt}
    {H : Subgroup (SymplecticAut ω)} {u v w : E}
    (hu : u ∈ transvectionRoots ω hAlt H) (hv : v ∈ transvectionRoots ω hAlt H)
    (hw : w ∈ transvectionRoots ω hAlt H) (huw : ω u w ≠ 0) (hvw : ω v w ≠ 0) :
    u + v ∈ transvectionRoots ω hAlt H := by
  by_cases huv : ω u v ≠ 0
  · exact add_mem_transvectionRoots_of_apply_ne_zero hu hv huv
  push Not at huv
  have hsubcase : ∀ v' ∈ transvectionRoots ω hAlt H, ω u v' = 0 → ω v' w ≠ 0 →
      ω u w + ω v' w ≠ 0 → u + v' ∈ transvectionRoots ω hAlt H := fun v' hv' huv' hv'w hsum ↦ by
    have htri := add_mem_transvectionRoots_of_apply_ne_zero
      (add_mem_transvectionRoots_of_apply_ne_zero hu hw huw) hv'
      (by rw [ω.add_left, huv', zero_add]; exact fun h0 ↦ hv'w (hAlt.isRefl w v' h0))
    have hfin := add_mem_transvectionRoots_of_apply_ne_zero htri
      (by simpa using smul_mem_transvectionRoots hw (-1 : K))
      (by rw [ω.neg_right, ω.add_left, ω.add_left, hAlt.self_eq_zero w, add_zero]
          exact neg_ne_zero.mpr hsum)
    rwa [show (u + w) + v' + (-w) = u + v' by abel] at hfin
  by_cases hsum : ω u w + ω v w ≠ 0
  · exact hsubcase v hv huv hvw hsum
  push Not at hsum
  have hu2v := hsubcase ((2 : K) • v) (smul_mem_transvectionRoots hv 2)
    (by rw [ω.smul_right, huv, mul_zero]) (by rw [ω.smul_left]; exact mul_ne_zero two_ne_zero hvw)
    (by rw [ω.smul_left, eq_neg_of_add_eq_zero_right hsum,
          show ω u w + 2 * -ω u w = -ω u w by ring]; exact neg_ne_zero.mpr huw)
  intro t
  have hpar := spTransvection_parallelogram hAlt
    (show ω (u + v) v = 0 by rw [ω.add_left, huv, hAlt.self_eq_zero v, add_zero]) (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero, show (u + v) + v = u + (2 : K) • v by rw [two_smul, add_assoc],
    add_sub_cancel_right] at hpar
  exact hpar ▸ H.mul_mem (H.mul_mem (hu2v (t / 2)) (hu (t / 2))) (hv (-t))

/-- Subspace extension inside `transvectionRoots`: if $V_0 \subseteq R(H)$ and $w \in R(H)$ is
non-orthogonal to $V_0$, then $V_0 + K w \subseteq R(H)$. -/
theorem span_sup_singleton_subset_transvectionRoots [CharZero K] {ω : BilinForm K E}
    {hAlt : ω.IsAlt} {H : Subgroup (SymplecticAut ω)} {V₀ : Submodule K E}
    (hV₀ : (V₀ : Set E) ⊆ transvectionRoots ω hAlt H) {w : E}
    (hw : w ∈ transvectionRoots ω hAlt H) {u : E} (hu : u ∈ V₀) (huw : ω u w ≠ 0) :
    ((V₀ ⊔ (K ∙ w) : Submodule K E) : Set E) ⊆ transvectionRoots ω hAlt H := by
  intro z hz
  rcases Submodule.mem_sup.mp (SetLike.mem_coe.mp hz) with ⟨x, hx, y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
  by_cases ha : a = 0
  · subst ha; simpa using hV₀ hx
  let w' : E := a • w
  have hw' := smul_mem_transvectionRoots hw a
  have huw' : ω u w' ≠ 0 := by rw [ω.smul_right]; exact mul_ne_zero ha huw
  by_cases hxw' : ω x w' ≠ 0
  · exact add_mem_transvectionRoots_of_apply_ne_zero (hV₀ hx) hw' hxw'
  push Not at hxw'
  by_cases hxu : ω x u ≠ 0
  · exact add_mem_transvectionRoots_of_bridge (hV₀ hx) hw' (hV₀ hu) hxu
      (fun h0 ↦ huw' (hAlt.isRefl w' u h0))
  push Not at hxu
  have hy_mem := add_mem_transvectionRoots_of_apply_ne_zero (hV₀ (V₀.add_mem hx hu)) hw'
    (by rw [ω.add_left, hxw', zero_add]; exact huw')
  have hres := add_mem_transvectionRoots_of_apply_ne_zero hy_mem (hV₀ (V₀.neg_mem hu)) (by
    rw [ω.neg_right, ω.add_left, ω.add_left, hxu, hAlt.self_eq_zero u, zero_add, zero_add,
      ← hAlt.neg_eq u w', neg_neg]; exact huw')
  rwa [show (x + u) + w' + (-u) = x + w' by abel] at hres

/-- **Kazhdan–Margulis Symplectic Transvection Generation Theorem**: over a characteristic-zero
field $K$ on a finite-dimensional nondegenerate alternating space $(E, \omega)$, if
$H = \langle T_{s, t} \mid s \in S,\, t \in K \rangle$ acts irreducibly on $E$, then
`transvectionRoots ω hAlt H = Set.univ` and $H = \mathrm{Sp}(E, \omega)$. -/
theorem kazhdanMargulis_spTransvectionSubgroupOn_eq_top [CharZero K] [FiniteDimensional K E]
    {ω : BilinForm K E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) {S : Set E}
    (hIrr : ActsIrreducibly (spTransvectionSubgroupOn ω hAlt S)) :
    transvectionRoots ω hAlt (spTransvectionSubgroupOn ω hAlt S) = Set.univ ∧
      spTransvectionSubgroupOn ω hAlt S = ⊤ := by
  classical
  let H := spTransvectionSubgroupOn ω hAlt S
  let R := transvectionRoots ω hAlt H
  have hS_sub : S ⊆ R := fun s hs c ↦ Subgroup.subset_closure ⟨s, hs, c, rfl⟩
  have hR_ne_zero : ∃ δ ∈ R, δ ≠ 0 := by
    by_contra! hall
    have hHbot : H = ⊥ := eq_bot_iff.mpr <| (Subgroup.closure_le (K := ⊥)).mpr fun g hg ↦ by
      rcases hg with ⟨s, hs, c, rfl⟩
      rw [hall s (hS_sub hs), spTransvection_zero_left]; exact Subgroup.one_mem ⊥
    have : Nontrivial E := hIrr.1
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hfin2 := two_le_finrank_of_nondegenerate hAlt hNondeg
    rcases hIrr.2 (K ∙ e) (fun g hg ↦ by
        change g ∈ H at hg; rw [hHbot, Subgroup.mem_bot] at hg; subst hg; simp) with hbot | htop
    · exact he (Submodule.span_singleton_eq_bot.mp hbot)
    · have : Module.finrank K E = 1 :=
        (finrank_top K E).symm.trans (htop ▸ finrank_span_singleton he)
      omega
  obtain ⟨δ, hδR, hδ0⟩ := hR_ne_zero
  let nums : Finset ℕ := (Finset.range (Module.finrank K E + 1)).filter
    fun n ↦ ∃ V₀ : Submodule K E, (V₀ : Set E) ⊆ R ∧ V₀ ≠ ⊥ ∧ Module.finrank K V₀ = n
  have hnums_ne : nums.Nonempty := ⟨Module.finrank K (K ∙ δ), Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), K ∙ δ,
      fun v hv ↦ by
        rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
        exact smul_mem_transvectionRoots hδR a,
      mt Submodule.span_singleton_eq_bot.mp hδ0, rfl⟩⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hnums_ne
  obtain ⟨V₀, hV₀R, hV₀_ne, hV₀_fr⟩ := (Finset.mem_filter.mp (Finset.mem_of_max hm)).2
  have hR_split : R ⊆ (V₀ : Set E) ∪ (ω.orthogonal V₀ : Set E) := fun w hw ↦ by
    by_cases horth : w ∈ ω.orthogonal V₀
    · exact Or.inr horth
    · rw [BilinForm.mem_orthogonal_iff] at horth; push Not at horth
      obtain ⟨u, hu, huw⟩ := horth
      have hfr_le : Module.finrank K (V₀ ⊔ (K ∙ w) : Submodule K E) ≤ Module.finrank K V₀ :=
        hV₀_fr ▸ Finset.le_max_of_eq (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), V₀ ⊔ (K ∙ w),
            span_sup_singleton_subset_transvectionRoots hV₀R hw hu huw,
            fun hbot ↦ hV₀_ne (le_bot_iff.mp (le_sup_left.trans hbot.le)), rfl⟩) hm
      exact Or.inl <| (Submodule.eq_of_le_of_finrank_le le_sup_left hfr_le) ▸
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have hV₀_top : V₀ = ⊤ := (hIrr.2 V₀ fun g hg ↦ by
    have hpres := (mem_submodules_of_mem_spTransvectionSubgroupOn hAlt
      (fun u hu v hv ↦ BilinForm.mem_orthogonal_iff.mp hv u hu) (hS_sub.trans hR_split) hg).1
    rintro _ ⟨x, hx, rfl⟩; exact hpres x hx).resolve_left hV₀_ne
  have hR_univ : R = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v ↦ hV₀R (hV₀_top ▸ Submodule.mem_top)
  refine ⟨hR_univ, eq_top_iff.mpr ?_⟩
  rw [← spTransvectionSubgroup_eq_top hAlt hNondeg]
  exact (Subgroup.closure_le (K := H)).mpr fun g hg ↦ by
    rcases hg with ⟨v, c, rfl⟩; exact (Set.eq_univ_iff_forall.mp hR_univ v) c

/-- Orbit-connected specialization: if a finite subset $S_0$ of a $G$-orbit spans $E$ with
connected `nonOrthoGraph`, then the orbit transvection subgroup equals $\mathrm{Sp}(E, \omega)$. -/
theorem kazhdanMargulis_orbit_transvectionSubgroup_eq_top [CharZero K] [FiniteDimensional K E]
    [Nontrivial E] {ω : BilinForm K E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate)
    {G : Subgroup (SymplecticAut ω)} {δ : E} {S₀ : Finset E}
    (hS₀_orb : ∀ v ∈ S₀, ∃ g ∈ G, ((g : SymplecticAut ω) : E ≃ₗ[K] E) δ = v)
    (hSpan : Submodule.span K (S₀ : Set E) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S₀).Connected) :
    spTransvectionSubgroupOn ω hAlt {v : E | ∃ g ∈ G, ((g : SymplecticAut ω) : E ≃ₗ[K] E) δ = v} =
      ⊤ :=
  (kazhdanMargulis_spTransvectionSubgroupOn_eq_top hAlt hNondeg
    (actsIrreducibly_of_connected_nonOrthoGraph hAlt hNondeg hSpan hConn
      fun v hv ↦ Subgroup.subset_closure ⟨v, hS₀_orb v hv, 1, rfl⟩)).2

end KazhdanMargulisGroup

section DeligneWeilISec3Coinvariants

variable {K : Type u} {E : Type v} [Field K] [AddCommGroup E] [Module K E]

/-- A symplectic similitude $F : E \simeq_K E$ with multiplier $\lambda \in K$ satisfies
$\omega(F u, F v) = \lambda \cdot \omega(u, v)$ for all $u, v \in E$. -/
@[expose] def IsSymplecticSimilitude (ω : BilinForm K E) (F : E ≃ₗ[K] E) (lam : K) : Prop :=
  ∀ u v : E, ω (F u) (F v) = lam * ω u v

/-- Rescaling a symplectic similitude of multiplier $\mu^2$ ($\mu \ne 0$) by $\mu^{-1}$ yields an
element of `SymplecticAut ω`. -/
@[expose] def symplecticAutOfSimilitude {ω : BilinForm K E} {F : E ≃ₗ[K] E} {μ : K}
    (hμ : μ ≠ 0) (hSim : IsSymplecticSimilitude ω F (μ ^ 2)) : SymplecticAut ω :=
  ⟨{ toFun := fun v ↦ μ⁻¹ • F v
     map_add' := fun u v ↦ by rw [map_add, smul_add]
     map_smul' := fun r v ↦ by rw [map_smul, RingHom.id_apply, smul_comm]
     invFun := fun v ↦ F.symm (μ • v)
     left_inv := fun v ↦ by
       dsimp only; rw [smul_smul, mul_inv_cancel₀ hμ, one_smul, F.symm_apply_apply]
     right_inv := fun v ↦ by
       dsimp only; rw [F.apply_symm_apply, smul_smul, inv_mul_cancel₀ hμ, one_smul] },
   fun u v ↦ by
     change ω (μ⁻¹ • F u) (μ⁻¹ • F v) = ω u v
     rw [ω.smul_left, ω.smul_right, hSim u v]
     have hinv : μ⁻¹ * (μ⁻¹ * μ ^ 2) = 1 := by field_simp [hμ]
     rw [show μ⁻¹ * (μ⁻¹ * (μ ^ 2 * ω u v)) = (μ⁻¹ * (μ⁻¹ * μ ^ 2)) * ω u v by ring, hinv,
       one_mul]⟩

/-- Evaluation of `symplecticAutOfSimilitude`. -/
@[simp] theorem symplecticAutOfSimilitude_apply {ω : BilinForm K E} {F : E ≃ₗ[K] E} {μ : K}
    (hμ : μ ≠ 0) (hSim : IsSymplecticSimilitude ω F (μ ^ 2)) (v : E) :
    ((symplecticAutOfSimilitude hμ hSim : SymplecticAut ω) : E ≃ₗ[K] E) v = μ⁻¹ • F v := rfl

/-- The $m$-th tensor power endomorphism $f^{\otimes m}$ on $\bigotimes_{i : \mathrm{Fin}\, m} E$.
-/
@[expose] def tensorPowMap (m : ℕ) (f : Module.End K E) : Module.End K (⨂[K] _ : Fin m, E) :=
  PiTensorProduct.map (fun _ : Fin m ↦ f)

/-- On pure tensors, `tensorPowMap m f` applies $f$ factorwise. -/
@[simp] theorem tensorPowMap_tprod (m : ℕ) (f : Module.End K E) (v : Fin m → E) :
    tensorPowMap m f (PiTensorProduct.tprod K v) = PiTensorProduct.tprod K (fun i ↦ f (v i)) :=
  PiTensorProduct.map_tprod _ _

/-- `tensorPowMap m` is multiplicative under composition of endomorphisms. -/
theorem tensorPowMap_comp (m : ℕ) (f g : Module.End K E) :
    tensorPowMap m (f ∘ₗ g) = tensorPowMap m f ∘ₗ tensorPowMap m g :=
  PiTensorProduct.map_comp (fun _ : Fin m ↦ f) (fun _ : Fin m ↦ g)

/-- Scaling $f$ by $c \in K$ scales $f^{\otimes m}$ by $c^m$. -/
theorem tensorPowMap_smul (m : ℕ) (c : K) (f : Module.End K E) :
    tensorPowMap m (c • f) = (c ^ m) • tensorPowMap m f := PiTensorProduct.ext <| by
  ext v; simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, tensorPowMap_tprod]
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ : Fin m ↦ c)
    (fun i ↦ f (v i)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

/-- Augmentation submodule $\langle h^{\otimes m} x - x \mid h \in H \rangle \le E^{\otimes m}$. -/
@[expose] def tensorPowCoinvSubmodule {ω : BilinForm K E} (H : Subgroup (SymplecticAut ω))
    (m : ℕ) : Submodule K (⨂[K] _ : Fin m, E) :=
  Submodule.span K {y | ∃ h ∈ H, ∃ x : ⨂[K] _ : Fin m, E,
    tensorPowMap m ((h : SymplecticAut ω) : E ≃ₗ[K] E).toLinearMap x - x = y}

/-- The $H$-coinvariant quotient $(E^{\otimes m})_H$. -/
abbrev tensorPowCoinv {ω : BilinForm K E} (H : Subgroup (SymplecticAut ω)) (m : ℕ) : Type _ :=
  (⨂[K] _ : Fin m, E) ⧸ tensorPowCoinvSubmodule H m

/-- Conjugating a symplectic automorphism by a symplectic similitude preserves `SymplecticAut ω`.
-/
theorem conj_mem_symplecticAut_of_similitude {ω : BilinForm K E} {F : E ≃ₗ[K] E} {lam : K}
    (hSim : IsSymplecticSimilitude ω F lam) (h : SymplecticAut ω) :
    F * (h : E ≃ₗ[K] E) * F⁻¹ ∈ SymplecticAut ω := fun u v ↦ by
  change ω (F ((h : E ≃ₗ[K] E) (F.symm u))) (F ((h : E ≃ₗ[K] E) (F.symm v))) = ω u v
  rw [hSim, symplecticAut_preserve h]
  have hback := hSim (F.symm u) (F.symm v)
  rw [F.apply_symm_apply, F.apply_symm_apply] at hback; exact hback.symm

/-- A symplectic similitude preserves the full symplectic coinvariant augmentation submodule. -/
theorem tensorPowMap_similitude_preserves_coinv {ω : BilinForm K E}
    {H : Subgroup (SymplecticAut ω)} (hH : H = ⊤) {F : E ≃ₗ[K] E} {lam : K}
    (hSim : IsSymplecticSimilitude ω F lam) (m : ℕ) :
    (tensorPowCoinvSubmodule H m).map (tensorPowMap m F.toLinearMap) ≤
      tensorPowCoinvSubmodule H m := by
  dsimp only [tensorPowCoinvSubmodule]
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨h, _, x, rfl⟩, rfl⟩
  let h' : SymplecticAut ω := ⟨F * (h : E ≃ₗ[K] E) * F⁻¹,
    conj_mem_symplecticAut_of_similitude hSim h⟩
  have hcomp : F.toLinearMap ∘ₗ (h : E ≃ₗ[K] E).toLinearMap =
      (h' : E ≃ₗ[K] E).toLinearMap ∘ₗ F.toLinearMap := by
    ext v
    change F ((h : E ≃ₗ[K] E) v) = F ((h : E ≃ₗ[K] E) (F.symm (F v)))
    rw [F.symm_apply_apply]
  have heq : tensorPowMap m F.toLinearMap (tensorPowMap m (h : E ≃ₗ[K] E).toLinearMap x - x) =
      tensorPowMap m (h' : E ≃ₗ[K] E).toLinearMap (tensorPowMap m F.toLinearMap x) -
        tensorPowMap m F.toLinearMap x := by
    rw [map_sub]; congr 1
    rw [← LinearMap.comp_apply, ← tensorPowMap_comp, hcomp, tensorPowMap_comp, LinearMap.comp_apply]
  exact heq ▸ Submodule.subset_span
    ⟨h', hH ▸ Subgroup.mem_top h', tensorPowMap m F.toLinearMap x, rfl⟩

/-- Induced endomorphism of a symplectic similitude $F$ on $(E^{\otimes m})_H$ for
$H = \mathrm{Sp}(E, \omega)$. -/
@[expose] def tensorPowCoinvMap {ω : BilinForm K E} {H : Subgroup (SymplecticAut ω)} (hH : H = ⊤)
    {F : E ≃ₗ[K] E} {lam : K} (hSim : IsSymplecticSimilitude ω F lam) (m : ℕ) :
    Module.End K (tensorPowCoinv H m) :=
  Submodule.mapQ (tensorPowCoinvSubmodule H m) (tensorPowCoinvSubmodule H m)
    (tensorPowMap m F.toLinearMap)
    (Submodule.map_le_iff_le_comap.mp (tensorPowMap_similitude_preserves_coinv hH hSim m))

/-- Action of `tensorPowCoinvMap` on quotient classes. -/
@[simp]
theorem tensorPowCoinvMap_mkQ {ω : BilinForm K E} {H : Subgroup (SymplecticAut ω)}
    (hH : H = ⊤) {F : E ≃ₗ[K] E} {lam : K} (hSim : IsSymplecticSimilitude ω F lam) (m : ℕ)
    (x : ⨂[K] _ : Fin m, E) :
    tensorPowCoinvMap hH hSim m (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (tensorPowMap m F.toLinearMap x) : tensorPowCoinv H m) := rfl

/-- **Deligne *Weil I* §3 (Thm. 3.2 / (3.7), Coinvariant Scalar-Action)**: if $H = \mathrm{Sp}(E,
\omega)$ and $F : E \simeq_K E$ is a symplectic similitude of multiplier $\lambda = \mu^2$
($\mu \ne 0$), then $F^{\otimes 2k}$ acts on $(E^{\otimes 2k})_H$ by the exact scalar
$\mu^{2k} = \lambda^k$. -/
theorem deligne_weilI_sec3_coinv_scalar {ω : BilinForm K E} {H : Subgroup (SymplecticAut ω)}
    (hH : H = ⊤) {F : E ≃ₗ[K] E} {μ : K} (hμ : μ ≠ 0)
    (hSim : IsSymplecticSimilitude ω F (μ ^ 2)) (k : ℕ) :
    tensorPowCoinvMap hH hSim (2 * k) =
      ((μ ^ 2) ^ k) • (LinearMap.id : Module.End K (tensorPowCoinv H (2 * k))) := by
  let g : SymplecticAut ω := symplecticAutOfSimilitude hμ hSim
  have hF_eq : F.toLinearMap = μ • (g : E ≃ₗ[K] E).toLinearMap := by
    ext v; simp [g, smul_smul, mul_inv_cancel₀ hμ]
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (tensorPowCoinvSubmodule H (2 * k)) q
  rw [Submodule.mkQ_apply, tensorPowCoinvMap_mkQ, hF_eq, tensorPowMap_smul,
    LinearMap.smul_apply, ← Submodule.mkQ_apply (tensorPowCoinvSubmodule H (2 * k)),
    map_smul, LinearMap.smul_apply, LinearMap.id_apply, ← pow_mul]
  congr 1; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]; exact Submodule.subset_span ⟨g, hH ▸ Subgroup.mem_top g, x, rfl⟩

/-- **Deligne *Weil I* §3 (Twisted Coinvariant Eigenvalue Modulus)**: after twisting
by $q_K$ ($\|\iota(q_K)\| = q$), every eigenvalue $\alpha$ of $q_K \cdot F^{\otimes 2k}$ on
$(E^{\otimes 2k})_H$ has modulus $q^{k w + 1}$ whenever $\|\iota(\mu^2)\| = q^w$. -/
theorem deligne_weilI_sec3_twisted_coinv_purity {ω : BilinForm K E}
    {H : Subgroup (SymplecticAut ω)} (hH : H = ⊤) {F : E ≃ₗ[K] E} {μ : K} (hμ : μ ≠ 0)
    (hSim : IsSymplecticSimilitude ω F (μ ^ 2)) (k : ℕ) (ι : K →+* ℂ)
    {q : ℕ} (hq : 1 ≤ q) (w : ℤ) {q_K : K} (hq_K : ‖ι q_K‖ = (q : ℝ))
    (hlam_norm : ‖ι (μ ^ 2)‖ = (q : ℝ) ^ (w : ℝ)) :
    let T := q_K • tensorPowCoinvMap hH hSim (2 * k)
    (∀ α : K, Module.End.HasEigenvalue T α →
        ‖ι α‖ = (q : ℝ) ^ ((k : ℝ) * (w : ℝ) + 1)) ∧
      Module.End.IsIotaPunctuallyPure ι q 1 (2 * ((k : ℤ) * w + 1)) T := by
  intro T
  have hT : T = (q_K * (μ ^ 2) ^ k) • LinearMap.id := by
    simp only [T, deligne_weilI_sec3_coinv_scalar hH hμ hSim k, smul_smul]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmain : ∀ α : K, Module.End.HasEigenvalue T α →
      ‖ι α‖ = (q : ℝ) ^ ((k : ℝ) * (w : ℝ) + 1) := fun α hα ↦ by
    rw [hT, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
    obtain ⟨v, hv, hv0⟩ := hα
    rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply] at hv
    have hα_eq : α = q_K * (μ ^ 2) ^ k :=
      (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hv, sub_self])).resolve_right hv0)).symm
    rw [hα_eq, map_mul, map_pow, norm_mul, norm_pow, hq_K, hlam_norm, ← Real.rpow_natCast,
      ← Real.rpow_mul hq_pos.le, Real.rpow_add hq_pos, Real.rpow_one, mul_comm (w : ℝ), mul_comm]
  exact ⟨hmain, fun α hα ↦ by rw [hmain α hα]; congr 1; push_cast; ring⟩

end DeligneWeilISec3Coinvariants

/-! ### 2. Vivanti–Pringsheim Positivity and Even-Moment Euler Products -/

section VivantiPringsheim

private theorem summable_norm_mul_pow_of_poly_exp_bound {a : ℕ → ℂ} {C B : ℝ} {e : ℕ}
    (hB : 0 < B) (hbd : ∀ m : ℕ, ‖a m‖ ≤ C * ((m + 1 : ℝ) ^ e) * B ^ m)
    {z : ℂ} (hz : ‖z‖ < B⁻¹) : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  by_cases hz0 : z = 0
  · subst hz0
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [show n ≠ 0 by simpa using hn]
  · have hq_pos : 0 < ‖z‖ * B := mul_pos (norm_pos_iff.mpr hz0) hB
    have hq_lt : ‖‖z‖ * B‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq_pos]
      exact (mul_lt_mul_of_pos_right hz hB).trans_eq (inv_mul_cancel₀ hB.ne')
    have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ e * (‖z‖ * B) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one e hq_lt
    have hmaj : Summable (fun m : ℕ ↦ C * ((m + 1 : ℝ) ^ e) * (‖z‖ * B) ^ m) :=
      (((summable_nat_add_iff 1).mpr hbase).mul_left (C * (‖z‖ * B)⁻¹)).congr fun m ↦ by
        rw [Nat.cast_add, Nat.cast_one, pow_succ,
          show C * (‖z‖ * B)⁻¹ * (((m : ℝ) + 1) ^ e * ((‖z‖ * B) ^ m * (‖z‖ * B))) =
            C * ((m : ℝ) + 1) ^ e * (‖z‖ * B) ^ m * ((‖z‖ * B)⁻¹ * (‖z‖ * B)) by ring,
          inv_mul_cancel₀ hq_pos.ne', mul_one]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
    rw [norm_mul, norm_pow, mul_pow, mul_comm (‖z‖ ^ m), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd m) (pow_nonneg (norm_nonneg z) m)

private theorem poly_eval_mul_tsum_eq {P Q : Polynomial ℂ} {F : PowerSeries ℂ}
    (hEq : (Q : PowerSeries ℂ) * F = (P : PowerSeries ℂ)) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n F * z ^ n‖)) :
    Q.eval z * (∑' n : ℕ, PowerSeries.coeff n F * z ^ n) = P.eval z := by
  let g : ℕ → ℕ → ℂ := fun j m ↦
    if j ≤ m then Q.coeff j * PowerSeries.coeff (m - j) F * z ^ m else 0
  have hg_has : ∀ j : ℕ, HasSum (g j)
      (Q.coeff j * z ^ j * ∑' n : ℕ, PowerSeries.coeff n F * z ^ n) := fun j ↦ by
    rw [← hasSum_nat_add_iff' j, Finset.sum_eq_zero fun m hm ↦ by
        simp [g, not_le.mpr (Finset.mem_range.mp hm)], sub_zero]
    refine (hsum.of_norm.hasSum.mul_left (Q.coeff j * z ^ j)).congr_fun fun n ↦ ?_
    simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
  have htot := hasSum_sum fun j (_ : j ∈ Finset.range (Q.natDegree + 1)) ↦ hg_has j
  rw [← Finset.sum_mul, ← Polynomial.eval_eq_sum_range] at htot
  refine (htot.congr_fun fun m ↦ ?_).unique (by
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hm))), zero_mul])
  have hcoeff : (∑ j ∈ Finset.range (Q.natDegree + 1),
      if j ≤ m then Q.coeff j * PowerSeries.coeff (m - j) F else 0) = P.coeff m := by
    have hPm := congr_arg (PowerSeries.coeff m) hEq
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hPm
    rw [← hPm]; symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (· ≤ Q.natDegree),
      show (∑ j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ j ≤ Q.natDegree),
          PowerSeries.coeff j (Q : PowerSeries ℂ) * PowerSeries.coeff (m - j) F) = 0 from
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_not_ge (Finset.mem_filter.mp hj).2), zero_mul], add_zero,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (Q.natDegree + 1)) (· ≤ m),
      show (∑ j ∈ (Finset.range (Q.natDegree + 1)).filter (fun j ↦ ¬ j ≤ m),
          if j ≤ m then Q.coeff j * PowerSeries.coeff (m - j) F else 0) = 0 from
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2], add_zero,
      show (Finset.range (m + 1)).filter (· ≤ Q.natDegree) =
        (Finset.range (Q.natDegree + 1)).filter (· ≤ m) by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [Polynomial.coeff_coe, (Finset.mem_filter.mp hj).2]
  rw [← hcoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjm : j ≤ m <;> simp [g, hjm]

/-- **Vivanti–Pringsheim Positivity Theorem for Complex Rational Functions**: if `P, Q ∈ ℂ[X]`
are coprime with `Q(0) = 1`, `Q * F = P` where `F(t) = ∑ c_n t^n` has nonnegative real
coefficients `c_n ≥ 0`, and `Q(r) ≠ 0` on `[0, R)` (`R > 0`), then `Q` is zero-free on
`{z ∈ ℂ | ‖z‖ < R}`, `∑ c_n z^n` converges absolutely there, and `Q(z) ∑ c_n z^n = P(z)`. -/
theorem vivantiPringsheim_rational (P Q : Polynomial ℂ) (hQ0 : Q.coeff 0 = 1)
    (hcop : IsCoprime P Q) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hEq : (Q : PowerSeries ℂ) * PowerSeries.mk (fun n ↦ (c n : ℂ)) = (P : PowerSeries ℂ))
    {R : ℝ} (hR : 0 < R) (hreal : ∀ r : ℝ, 0 ≤ r → r < R → Q.eval (r : ℂ) ≠ 0) :
    (∀ z : ℂ, ‖z‖ < R → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ < R → Summable (fun n ↦ ‖(c n : ℂ) * z ^ n‖)) ∧
    (∀ z : ℂ, ‖z‖ < R → Q.eval z * (∑' n : ℕ, (c n : ℂ) * z ^ n) = P.eval z) := by
  classical
  let F : PowerSeries ℂ := PowerSeries.mk fun n ↦ (c n : ℂ)
  have hQne : Q ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hQ0, h0, Polynomial.coeff_zero])
  have hno_roots : ∀ z : ℂ, ‖z‖ < R → Q.eval z ≠ 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨z₁, hz₁_lt, hz₁_root⟩ := hnot
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Finset.exists_min_image Q.roots.toFinset (fun w ↦ ‖w‖)
      ⟨z₁, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr hz₁_root)⟩
    have hz₀_root : Q.eval z₀ = 0 :=
      (Polynomial.mem_roots hQne).mp (Multiset.mem_toFinset.mp hz₀_mem)
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ one_ne_zero (by
      rw [h0, ← Polynomial.coeff_zero_eq_eval_zero, hQ0] at hz₀_root; exact hz₀_root)
    let r₀ : ℝ := ‖z₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀_ne
    have hr₀_lt : r₀ < R := lt_of_le_of_lt
      (hz₀_min z₁ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr hz₁_root))) hz₁_lt
    obtain ⟨C, _, hbd⟩ := Dwork.coeff_bound_of_poly_mul_eq_poly F P Q hQ0 (inv_pos.mpr hr₀_pos)
      (fun w hw ↦ by rw [inv_inv]; exact hz₀_min w (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hQne).mpr hw))) hEq
    have hbd' : ∀ m, ‖(c m : ℂ)‖ ≤ C * ((m + 1 : ℝ) ^ Q.natDegree) * (r₀⁻¹) ^ m := fun m ↦ by
      simpa [F] using hbd m
    let t : ℝ → ℂ := fun r ↦ ((r / r₀ : ℝ) : ℂ) * z₀
    have hineq : ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        ‖P.eval (t r)‖ * ‖Q.eval (r : ℂ)‖ ≤ ‖P.eval (r : ℂ)‖ * ‖Q.eval (t r)‖ := fun r hr ↦ by
      have htr_norm : ‖t r‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hr.1 hr₀_pos).le,
          div_mul_cancel₀ r hr₀_pos.ne']
      have hsum_t := summable_norm_mul_pow_of_poly_exp_bound (inv_pos.mpr hr₀_pos) hbd'
        (by rw [htr_norm, inv_inv]; exact hr.2)
      have hsum_r := summable_norm_mul_pow_of_poly_exp_bound (inv_pos.mpr hr₀_pos) hbd'
        (z := (r : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le, inv_inv]; exact hr.2)
      have hPt := poly_eval_mul_tsum_eq hEq (z := t r) (by simpa [F] using hsum_t)
      have hPr := poly_eval_mul_tsum_eq hEq (z := (r : ℂ)) (by simpa [F] using hsum_r)
      simp only [PowerSeries.coeff_mk] at hPt hPr
      have htri : ‖∑' n : ℕ, (c n : ℂ) * (t r) ^ n‖ ≤ ‖∑' n : ℕ, (c n : ℂ) * (r : ℂ) ^ n‖ := by
        have hreal_tsum : ∑' n : ℕ, (c n : ℂ) * (r : ℂ) ^ n =
            ((∑' n : ℕ, c n * r ^ n : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]; congr 1; ext n; push_cast; rfl
        rw [hreal_tsum, Complex.norm_real,
          Real.norm_of_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hc n) (pow_nonneg hr.1.le n))]
        refine (norm_tsum_le_tsum_norm hsum_t).trans (le_of_eq ?_)
        congr 1; ext n
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc n), htr_norm]
      have hmul := mul_le_mul_of_nonneg_left htri
        (mul_nonneg (norm_nonneg (Q.eval (t r))) (norm_nonneg (Q.eval (r : ℂ))))
      exact (show ‖P.eval (t r)‖ * ‖Q.eval (r : ℂ)‖ = _ by rw [← hPt, norm_mul]; ring).trans_le <|
        hmul.trans_eq (by rw [← hPr, norm_mul]; ring)
    have ht_lim : Filter.Tendsto t (𝓝[<] r₀) (𝓝 z₀) := by
      have ht_cont : Continuous t :=
        (Complex.continuous_ofReal.comp (continuous_id.div_const r₀)).mul continuous_const
      have h : Filter.Tendsto t (𝓝[<] r₀) (𝓝 (t r₀)) :=
        (ht_cont.tendsto r₀).mono_left nhdsWithin_le_nhds
      rwa [show t r₀ = z₀ by
        change ((r₀ / r₀ : ℝ) : ℂ) * z₀ = z₀
        rw [div_self hr₀_pos.ne', Complex.ofReal_one, one_mul]] at h
    have hr_lim : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] r₀) (𝓝 (r₀ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto r₀).mono_left nhdsWithin_le_nhds
    have hPz₀ : P.eval z₀ = 0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left (by
      simpa [hz₀_root] using le_of_tendsto_of_tendsto
        (((P.continuous.tendsto z₀ |>.comp ht_lim).norm).mul
          ((Q.continuous.tendsto (r₀ : ℂ) |>.comp hr_lim).norm))
        (((P.continuous.tendsto (r₀ : ℂ) |>.comp hr_lim).norm).mul
          ((Q.continuous.tendsto z₀ |>.comp ht_lim).norm))
        (by filter_upwards [Ioo_mem_nhdsLT hr₀_pos] with r hr; exact hineq r hr))
      (norm_pos_iff.mpr (hreal r₀ hr₀_pos.le hr₀_lt))) (norm_nonneg _))
    obtain ⟨A, B, hAB⟩ := hcop
    have h1 := congr_arg (Polynomial.eval z₀) hAB
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hPz₀, hz₀_root,
      mul_zero, add_zero] at h1; exact zero_ne_one h1
  obtain ⟨C, _, hbd⟩ := Dwork.coeff_bound_of_poly_mul_eq_poly F P Q hQ0 (inv_pos.mpr hR)
    (fun w hw ↦ by rw [inv_inv]; exact not_lt.mp fun hlt ↦ hno_roots w hlt hw) hEq
  have hsum_all : ∀ z : ℂ, ‖z‖ < R → Summable (fun n ↦ ‖(c n : ℂ) * z ^ n‖) := fun z hz ↦
    summable_norm_mul_pow_of_poly_exp_bound (inv_pos.mpr hR)
      (fun m ↦ by simpa [F] using hbd m) (by rwa [inv_inv])
  exact ⟨hno_roots, hsum_all, fun z hz ↦ by
    simpa [F] using poly_eval_mul_tsum_eq hEq (by simpa [F] using hsum_all z hz)⟩

end VivantiPringsheim

section EvenMomentEulerProducts

/-- If a complex tuple $\alpha : \mathrm{Fin}\, d \to \mathbb{C}$ has real power sums, then its
$2k$-th tensor-power sums equal $(\sum_j \alpha_j^m)^{2k} \ge 0$. -/
theorem powerSum_even_pow_nonneg {d : ℕ} {α : Fin d → ℂ}
    (hreal : ∀ m : ℕ, 1 ≤ m → (∑ j : Fin d, α j ^ m).im = 0) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ u : Fin (2 * k) → Fin d, (∏ r : Fin (2 * k), α (u r)) ^ m) =
        (((∑ j : Fin d, α j ^ m).re ^ (2 * k) : ℝ) : ℂ) ∧
      0 ≤ (∑ j : Fin d, α j ^ m).re ^ (2 * k) := by
  have hprod : (∑ u : Fin (2 * k) → Fin d, (∏ r : Fin (2 * k), α (u r)) ^ m) =
      (∑ j : Fin d, α j ^ m) ^ (2 * k) := by
    simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * k)) (j : Fin d) ↦ α j ^ m), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hre : (∑ j : Fin d, α j ^ m) = (((∑ j : Fin d, α j ^ m).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hreal m hm])
  refine ⟨?_, by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k⟩
  conv_lhs => rw [hprod, hre]
  rw [Complex.ofReal_pow]

/-- Recursive coefficients of $\exp(\sum_{j \ge 1} a_j t^j / j)$ over $\mathbb{R}$. -/
@[expose] def expSeriesRealCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), a (j.1 + 1) * expSeriesRealCoeff a (n - j.1)
termination_by n => n

@[simp] theorem expSeriesRealCoeff_zero (a : ℕ → ℝ) : expSeriesRealCoeff a 0 = 1 := by
  simp [expSeriesRealCoeff]

theorem expSeriesRealCoeff_succ (a : ℕ → ℝ) (n : ℕ) :
    expSeriesRealCoeff a (n + 1) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), a (j.1 + 1) * expSeriesRealCoeff a (n - j.1) := by
  rw [expSeriesRealCoeff]

/-- Formal real exponential power series $\exp(\sum_{j \ge 1} a_j t^j / j) \in \mathbb{R}[[t]]$. -/
@[expose] def expPowerSeriesReal (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (expSeriesRealCoeff a)

@[simp] theorem constantCoeff_expPowerSeriesReal (a : ℕ → ℝ) :
    PowerSeries.constantCoeff (expPowerSeriesReal a) = 1 := by simp [expPowerSeriesReal]

/-- Logarithmic-derivative differential equation for `expPowerSeriesReal`. -/
theorem X_mul_derivative_expPowerSeriesReal (a : ℕ → ℝ) :
    PowerSeries.X * PowerSeries.derivative (expPowerSeriesReal a) =
      PowerSeries.mk (fun m ↦ if m = 0 then 0 else a m) * expPowerSeriesReal a := by
  ext m
  rcases m with _ | r
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
      expPowerSeriesReal]
    rw [expSeriesRealCoeff_succ, mul_comm, ← Nat.cast_succ,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Fin.sum_univ_eq_sum_range (fun j ↦ a (j + 1) * expSeriesRealCoeff a (r - j)) (r + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; omega

/-- Nonnegativity of all Taylor coefficients of `expPowerSeriesReal a` when `a j ≥ 0` (`j ≥ 1`). -/
theorem expSeriesRealCoeff_nonneg {a : ℕ → ℝ} (ha : ∀ j : ℕ, 1 ≤ j → 0 ≤ a j) (n : ℕ) :
    0 ≤ expSeriesRealCoeff a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | r
    · simp
    · rw [expSeriesRealCoeff_succ]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha _ (Nat.succ_pos j.1)) (ih _ (by omega)))

/-- Lower bound `a m / m ≤ expSeriesRealCoeff a m` for all `m ≥ 1` when `a ≥ 0`. -/
theorem div_le_expSeriesRealCoeff {a : ℕ → ℝ} (ha : ∀ j : ℕ, 1 ≤ j → 0 ≤ a j)
    {m : ℕ} (hm : 1 ≤ m) : a m / (m : ℝ) ≤ expSeriesRealCoeff a m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [expSeriesRealCoeff_succ, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  simpa using Finset.single_le_sum
    (f := fun j : Fin (r + 1) ↦ a (j.1 + 1) * expSeriesRealCoeff a (r - j.1))
    (fun j _ ↦ mul_nonneg (ha _ (Nat.succ_pos j.1)) (expSeriesRealCoeff_nonneg ha _))
    (Finset.mem_univ (Fin.last r))

private theorem eq_of_X_mul_derivative_eq {F G L : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : PowerSeries.X * PowerSeries.derivative F = L * F)
    (hG : PowerSeries.X * PowerSeries.derivative G = L * G)
    (hL0 : PowerSeries.constantCoeff L = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | r
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, hG0]
    · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) : ((r + 1 : ℕ) : ℂ) ≠ 0)
      have hFc := congr_arg (PowerSeries.coeff (r + 1)) hF
      have hGc := congr_arg (PowerSeries.coeff (r + 1)) hG
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm,
        ← Nat.cast_succ] at hFc hGc
      rw [hFc, hGc, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, zero_mul, zero_mul]
      · rw [ih p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]

/-- Inverse geometric factor `(1 - a t^{deg})⁻¹ = ∑_{m ≥ 0} a^m t^{m deg} ∈ ℂ[[t]]`. -/
@[expose] def invOneSubScaleXPow (a : ℂ) (deg : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if deg ∣ n then a ^ (n / deg) else 0

/-- Direct logarithmic-derivative identity for `invOneSubScaleXPow a deg`. -/
theorem X_mul_derivative_invOneSubScaleXPow (a : ℂ) {deg : ℕ} (hdeg : 1 ≤ deg) :
    PowerSeries.X * PowerSeries.derivative (invOneSubScaleXPow a deg) =
      PowerSeries.mk (fun n ↦ if n ≠ 0 ∧ deg ∣ n then (deg : ℂ) * a ^ (n / deg) else 0) *
        invOneSubScaleXPow a deg := by
  ext n
  rcases n with _ | r
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
    simp only [invOneSubScaleXPow, PowerSeries.coeff_mk]
    by_cases hd : deg ∣ r + 1
    · obtain ⟨q, hq⟩ := hd
      have hd' : deg ∣ r + 1 := ⟨q, hq⟩
      have hdiv : (r + 1) / deg = q := by rw [hq, Nat.mul_div_cancel_left _ hdeg]
      simp only [hd', ↓reduceIte, hdiv]
      let f : Fin q → ℕ × ℕ := fun j ↦ (deg * (j.1 + 1), deg * (q - (j.1 + 1)))
      have hf_mem : ∀ j : Fin q, f j ∈ Finset.antidiagonal (r + 1) := fun j ↦ by
        rw [Finset.mem_antidiagonal, hq]; dsimp only [f]; rw [← mul_add]; congr 1; omega
      have hf_inj : Function.Injective f := fun i j h ↦ Fin.ext <| by
        have := Nat.eq_of_mul_eq_mul_left hdeg (congr_arg Prod.fst h); omega
      rw [← Finset.sum_subset (s₁ := Finset.univ.image f)
        (Finset.image_subset_iff.mpr fun j _ ↦ hf_mem j)]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
        have hterm : ∀ j : Fin q,
            (if (f j).1 ≠ 0 ∧ deg ∣ (f j).1 then (deg : ℂ) * a ^ ((f j).1 / deg) else 0) *
              (if deg ∣ (f j).2 then a ^ ((f j).2 / deg) else 0) = (deg : ℂ) * a ^ q := fun j ↦ by
          have h1ne : deg * (j.1 + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _)
          simp only [f, h1ne, dvd_mul_right, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            Nat.mul_div_cancel_left _ hdeg]
          rw [mul_assoc, ← pow_add, show j.1 + 1 + (q - (j.1 + 1)) = q by omega]
        simp_rw [hterm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (r : ℂ) + 1 = (deg : ℂ) * (q : ℂ) by exact_mod_cast hq]; ring
      · intro p hp hnot
        by_cases h1 : p.1 ≠ 0 ∧ deg ∣ p.1
        · by_cases h2 : deg ∣ p.2
          · exfalso; apply hnot
            obtain ⟨⟨hp1_ne, ⟨k₁, hk₁⟩⟩, ⟨k₂, hk₂⟩⟩ := And.intro h1 h2
            have hk1_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero fun h0 ↦ hp1_ne (by simp [hk₁, h0])
            have hkq : k₁ + k₂ = q := Nat.eq_of_mul_eq_mul_left hdeg
              (by rw [mul_add, ← hk₁, ← hk₂, Finset.mem_antidiagonal.mp hp, hq])
            exact Finset.mem_image.mpr ⟨⟨k₁ - 1, by omega⟩, Finset.mem_univ _,
              Prod.ext (by dsimp only [f]; rw [Nat.sub_add_cancel hk1_pos, hk₁])
                (by dsimp only [f]; rw [Nat.sub_add_cancel hk1_pos,
                  show q - k₁ = k₂ by omega, hk₂])⟩
          · simp [h2]
        · simp [h1]
    · simp only [hd, ↓reduceIte, zero_mul]; symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases h1 : p.1 ≠ 0 ∧ deg ∣ p.1
      · simp [show ¬ deg ∣ p.2 from fun h2 ↦ hd ((Finset.mem_antidiagonal.mp hp) ▸ dvd_add h1.2 h2)]
      · simp [h1]

/-- Local $2k$-th tensor-power Euler factor at a closed point of degree `deg` with Frobenius
eigenvalues `α : Fin d → ℂ`. -/
@[expose] def localMomentEulerFactor {d : ℕ} (deg : ℕ) (α : Fin d → ℂ) (k : ℕ) : PowerSeries ℂ :=
  ∏ u : Fin (2 * k) → Fin d, invOneSubScaleXPow (∏ r : Fin (2 * k), α (u r)) deg

/-- Real logarithmic-derivative coefficient sequence for `localMomentEulerFactor`. -/
@[expose] def localMomentLogCoeff {d : ℕ} (deg : ℕ) (α : Fin d → ℂ) (k : ℕ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ deg ∣ n then (deg : ℝ) * (∑ j : Fin d, α j ^ (n / deg)).re ^ (2 * k) else 0

theorem localMomentLogCoeff_nonneg {d : ℕ} (deg : ℕ) (α : Fin d → ℂ) (k n : ℕ) :
    0 ≤ localMomentLogCoeff deg α k n := by
  unfold localMomentLogCoeff; split_ifs
  · exact mul_nonneg (Nat.cast_nonneg deg) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  · exact le_rfl

/-- **Local Even-Moment Exponential & Nonnegativity Identity**: when `1 ≤ deg` and all power sums
of `α` are real, `localMomentEulerFactor deg α k` equals
$\exp(\sum_{m \ge 1} ((\sum_j \alpha_j^m)^{2k} / m) t^{m \cdot \deg})$, with nonnegative real
Taylor coefficients (`c 0 = 1`, `c n ≥ 0`). -/
theorem localMomentEulerFactor_eq_expPowerSeriesReal {d : ℕ} {deg : ℕ} (hdeg : 1 ≤ deg)
    {α : Fin d → ℂ} (hreal : ∀ m : ℕ, 1 ≤ m → (∑ j : Fin d, α j ^ m).im = 0) (k : ℕ) :
    localMomentEulerFactor deg α k =
      PowerSeries.map Complex.ofRealHom (expPowerSeriesReal (localMomentLogCoeff deg α k)) := by
  let L : PowerSeries ℂ := PowerSeries.mk fun n ↦
    if n = 0 then 0 else ((localMomentLogCoeff deg α k n : ℝ) : ℂ)
  have hF0 : PowerSeries.constantCoeff (localMomentEulerFactor deg α k) = 1 := by
    rw [localMomentEulerFactor, map_prod]
    exact Finset.prod_eq_one fun _ _ ↦ by simp [invOneSubScaleXPow]
  have hG0 : PowerSeries.constantCoeff (PowerSeries.map Complex.ofRealHom
      (expPowerSeriesReal (localMomentLogCoeff deg α k))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expPowerSeriesReal, map_one]
  have hFder : PowerSeries.X * PowerSeries.derivative (localMomentEulerFactor deg α k) =
      L * localMomentEulerFactor deg α k := by
    rw [localMomentEulerFactor, Dwork.X_mul_derivative_prod_eq Finset.univ _ _ fun _ _ ↦
      X_mul_derivative_invOneSubScaleXPow _ hdeg]
    congr 1; ext n; simp only [L, map_sum, PowerSeries.coeff_mk, localMomentLogCoeff]
    by_cases hn : n ≠ 0 ∧ deg ∣ n
    · have hdiv_pos : 1 ≤ n / deg := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.1) hn.2) hdeg
      simp only [hn.1, hn.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [← Finset.mul_sum, (powerSum_even_pow_nonneg hreal k hdiv_pos).1]; push_cast; rfl
    · simp only [hn, ↓reduceIte, Finset.sum_const_zero]; split_ifs <;> simp
  have hGder : PowerSeries.X * PowerSeries.derivative
      (PowerSeries.map Complex.ofRealHom (expPowerSeriesReal (localMomentLogCoeff deg α k))) =
      L * PowerSeries.map Complex.ofRealHom (expPowerSeriesReal (localMomentLogCoeff deg α k)) := by
    have hmap_der : ∀ f : PowerSeries ℝ,
        PowerSeries.derivative (PowerSeries.map Complex.ofRealHom f) =
          PowerSeries.map Complex.ofRealHom (PowerSeries.derivative f) := fun f ↦ by
      ext n; simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
    have hR := congr_arg (PowerSeries.map Complex.ofRealHom)
      (X_mul_derivative_expPowerSeriesReal (localMomentLogCoeff deg α k))
    rw [map_mul, map_mul, PowerSeries.map_X, ← hmap_der] at hR
    convert hR using 2; ext n; simp only [L, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  exact eq_of_X_mul_derivative_eq hF0 hG0 hFder hGder (by simp [L])

/-- Real global $2k$-th moment Euler product $Z_{2k}(t) = \prod_x L_{x, 2k}(t) \in \mathbb{R}[[t]]$
over any locally-finite closed-point family `(I, deg, α)`. -/
@[expose] def globalMomentEulerProductReal {I : Type*} {d : ℕ} (deg : I → ℕ)
    (α : I → Fin d → ℂ) (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n
    (∏ x ∈ (hfin n).toFinset, expPowerSeriesReal (localMomentLogCoeff (deg x) (α x) k))

/-- Complex global $2k$-th moment Euler product $Z_{2k}(t) \in \mathbb{C}[[t]]$. -/
@[expose] def globalMomentEulerProduct {I : Type*} {d : ℕ} (deg : I → ℕ) (α : I → Fin d → ℂ)
    (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.map Complex.ofRealHom (globalMomentEulerProductReal deg α hfin k)

private theorem coeff_prod_nonneg {ι : Type*} (S : Finset ι) (f : ι → PowerSeries ℝ)
    (h0 : ∀ x ∈ S, PowerSeries.constantCoeff (f x) = 1)
    (hnn : ∀ x ∈ S, ∀ n, 0 ≤ PowerSeries.coeff n (f x)) :
    PowerSeries.constantCoeff (∏ x ∈ S, f x) = 1 ∧
      ∀ n, 0 ≤ PowerSeries.coeff n (∏ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨by simp, fun n ↦ by
      rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num⟩
  | insert a T ha ih =>
    obtain ⟨hT0, hTnn⟩ := ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hnn x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert ha]
    refine ⟨by rw [map_mul, h0 a (Finset.mem_insert_self a T), hT0, mul_one], fun n ↦ ?_⟩
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hnn a (Finset.mem_insert_self a T) p.1) (hTnn p.2)

private theorem expSeriesRealCoeff_eq_zero_of_lt_deg {d : ℕ} {deg : ℕ} (α : Fin d → ℂ) (k : ℕ)
    {n : ℕ} (hn0 : 1 ≤ n) (hn : n < deg) :
    expSeriesRealCoeff (localMomentLogCoeff deg α k) n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn0)
  rw [expSeriesRealCoeff_succ, Finset.sum_eq_zero fun j _ ↦ by
    have hndvd : ¬ deg ∣ j.1 + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j.1) (by omega)
    simp [localMomentLogCoeff, hndvd], mul_zero]

/-- **Global Euler Product Nonnegativity & Factorwise Coefficient Domination**: every coefficient
of `globalMomentEulerProductReal` is nonnegative (`coeff 0 = 1`), and dominates every local Euler
factor coefficientwise. -/
theorem coeff_localMomentEulerFactor_le_global {I : Type*} {d : ℕ} {deg : I → ℕ}
    (α : I → Fin d → ℂ) (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) (k : ℕ) :
    PowerSeries.coeff 0 (globalMomentEulerProductReal deg α hfin k) = 1 ∧
    (∀ n : ℕ, 0 ≤ PowerSeries.coeff n (globalMomentEulerProductReal deg α hfin k)) ∧
    (∀ (x : I) (n : ℕ), expSeriesRealCoeff (localMomentLogCoeff (deg x) (α x) k) n ≤
      PowerSeries.coeff n (globalMomentEulerProductReal deg α hfin k)) := by
  classical
  have hprod_prop : ∀ S : Finset I,
      PowerSeries.constantCoeff
          (∏ y ∈ S, expPowerSeriesReal (localMomentLogCoeff (deg y) (α y) k)) = 1 ∧
      ∀ n, 0 ≤ PowerSeries.coeff n
          (∏ y ∈ S, expPowerSeriesReal (localMomentLogCoeff (deg y) (α y) k)) := fun S ↦
    coeff_prod_nonneg S _ (fun _ _ ↦ constantCoeff_expPowerSeriesReal _) fun _ _ n ↦ by
      simp only [expPowerSeriesReal, PowerSeries.coeff_mk]
      exact expSeriesRealCoeff_nonneg (fun j _ ↦ localMomentLogCoeff_nonneg _ _ _ j) n
  have h0 : PowerSeries.coeff 0 (globalMomentEulerProductReal deg α hfin k) = 1 := by
    simp only [globalMomentEulerProductReal, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff]; exact (hprod_prop _).1
  have hnn : ∀ n, 0 ≤ PowerSeries.coeff n (globalMomentEulerProductReal deg α hfin k) := fun n ↦ by
    simp only [globalMomentEulerProductReal, PowerSeries.coeff_mk]; exact (hprod_prop _).2 n
  refine ⟨h0, hnn, fun x n ↦ ?_⟩
  by_cases hle : deg x ≤ n
  · simp only [globalMomentEulerProductReal, PowerSeries.coeff_mk]
    rw [← Finset.mul_prod_erase _ _ ((hfin n).mem_toFinset.mpr hle), PowerSeries.coeff_mul]
    simpa [expPowerSeriesReal, PowerSeries.coeff_zero_eq_constantCoeff, (hprod_prop _).1] using
      Finset.single_le_sum
        (f := fun p : ℕ × ℕ ↦
          PowerSeries.coeff p.1 (expPowerSeriesReal (localMomentLogCoeff (deg x) (α x) k)) *
          PowerSeries.coeff p.2 (∏ y ∈ (hfin n).toFinset.erase x,
            expPowerSeriesReal (localMomentLogCoeff (deg y) (α y) k)))
        (fun p _ ↦ mul_nonneg (by
            simp only [expPowerSeriesReal, PowerSeries.coeff_mk]
            exact expSeriesRealCoeff_nonneg (fun j _ ↦ localMomentLogCoeff_nonneg _ _ _ j) p.1)
          ((hprod_prop _).2 p.2))
        (Finset.mem_antidiagonal (a := (n, 0)) |>.mpr (add_zero n))
  · rcases n with _ | r
    · rw [h0, expSeriesRealCoeff_zero]
    · rw [expSeriesRealCoeff_eq_zero_of_lt_deg (α x) k (Nat.succ_pos r) (Nat.lt_of_not_ge hle)]
      exact hnn (r + 1)

/-- **Even-Moment Pointwise Eigenvalue Bound**: rationality of $Z_{2k}(t) = P_{2k}(t) / Q_{2k}(t)$
with coprime $P_{2k}, Q_{2k} \in \mathbb{C}[t]$, $Q_{2k}(0) = 1$, and $Q_{2k}(r) \ne 0$ on
$[0, q^{-(k w + 1)})$ implies complex pole-freeness on $\{‖z‖ < q^{-(k w + 1)}\}$ and the
pointwise bound $\|\alpha_{x, j}\|^{2k} \le q^{(k w + 1) \deg(x)}$. -/
theorem norm_pow_two_mul_le_of_rational_eulerProduct {I : Type*} {d : ℕ}
    {deg : I → ℕ} (hdeg : ∀ x : I, 1 ≤ deg x) {α : I → Fin d → ℂ}
    (hreal : ∀ (x : I) (m : ℕ), 1 ≤ m → (∑ j : Fin d, α x j ^ m).im = 0)
    (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) {q : ℕ} (hq : 1 ≤ q) (w : ℤ)
    (k : ℕ) (P Q : Polynomial ℂ) (hQ0 : Q.coeff 0 = 1) (hcop : IsCoprime P Q)
    (hEq : (Q : PowerSeries ℂ) * globalMomentEulerProduct deg α hfin k = (P : PowerSeries ℂ))
    (hreal_Q : ∀ r : ℝ, 0 ≤ r → r < (q : ℝ) ^ (-((k : ℝ) * (w : ℝ) + 1)) → Q.eval (r : ℂ) ≠ 0) :
    (∀ z : ℂ, ‖z‖ < (q : ℝ) ^ (-((k : ℝ) * (w : ℝ) + 1)) → Q.eval z ≠ 0) ∧
    (∀ (x : I) (j : Fin d),
      ‖α x j‖ ^ (2 * k) ≤ (q : ℝ) ^ (((k : ℝ) * (w : ℝ) + 1) * (deg x : ℝ))) := by
  let c : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (globalMomentEulerProductReal deg α hfin k)
  have hdom := coeff_localMomentEulerFactor_le_global α hfin k
  have hF_eq : globalMomentEulerProduct deg α hfin k = PowerSeries.mk fun n ↦ (c n : ℂ) := by
    ext n; simp [globalMomentEulerProduct, c]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hvp := vivantiPringsheim_rational P Q hQ0 hcop c hdom.2.1 (hF_eq ▸ hEq)
    (Real.rpow_pos_of_pos hq_pos _) hreal_Q
  refine ⟨hvp.1, fun x j ↦ ?_⟩
  let B : ℝ := (q : ℝ) ^ ((k : ℝ) * (w : ℝ) + 1)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hq_pos _
  obtain ⟨C, hC, hbd⟩ := Dwork.coeff_bound_of_poly_mul_eq_poly
    (globalMomentEulerProduct deg α hfin k) P Q hQ0 hB_pos
    (fun r hr ↦ by
      rw [(Real.rpow_neg hq_pos.le _).symm]; exact not_lt.mp fun hlt ↦ hvp.1 r hlt hr) hEq
  let e := Q.natDegree
  have hpow_bd : ∀ m : ℕ, 1 ≤ m →
      ‖∑ u : Fin (2 * k) → Fin d, (∏ r : Fin (2 * k), α x (u r)) ^ m‖ ≤
        (C * ((deg x : ℝ) ^ e)) * ((m + 1 : ℝ) ^ (e + 1)) * (B ^ deg x) ^ m := by
    intro m hm
    obtain ⟨hsum_eq, hsum_nn⟩ := powerSum_even_pow_nonneg (hreal x) k hm
    rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    have hlocal := div_le_expSeriesRealCoeff
      (fun n _ ↦ localMomentLogCoeff_nonneg (deg x) (α x) k n) (Nat.mul_pos hm (hdeg x))
    have hne : m * deg x ≠ 0 :=
      Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hm) (Nat.pos_iff_ne_zero.mp (hdeg x))
    have hdeg_pos : (0 : ℝ) < (deg x : ℝ) := Nat.cast_pos.mpr (hdeg x)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [show localMomentLogCoeff (deg x) (α x) k (m * deg x) =
        (deg x : ℝ) * (∑ i : Fin d, α x i ^ m).re ^ (2 * k) by
          simp [localMomentLogCoeff, hne, dvd_mul_left (deg x) m, Nat.mul_div_cancel m (hdeg x)],
      Nat.cast_mul, mul_comm (deg x : ℝ), mul_div_mul_right _ _ hdeg_pos.ne'] at hlocal
    have hc_bd : c (m * deg x) ≤ C * (((m * deg x : ℕ) + 1 : ℝ) ^ e) * B ^ (m * deg x) := by
      have h1 := hbd (m * deg x)
      rwa [hF_eq, PowerSeries.coeff_mk, Complex.norm_real, Real.norm_of_nonneg (hdom.2.1 _)] at h1
    have hle1 : (∑ i : Fin d, α x i ^ m).re ^ (2 * k) ≤
        (m : ℝ) * (C * (((m * deg x : ℕ) + 1 : ℝ) ^ e) * B ^ (m * deg x)) := by
      have h := (div_le_iff₀ hm_pos).mp ((hlocal.trans (hdom.2.2 x (m * deg x))).trans hc_bd)
      linarith
    have hdeg1 : (1 : ℝ) ≤ (deg x : ℝ) := Nat.one_le_cast.mpr (hdeg x)
    have hpoly_pow : (((m * deg x : ℕ) + 1 : ℝ) ^ e) ≤ (deg x : ℝ) ^ e * (m + 1 : ℝ) ^ e := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by rw [Nat.cast_mul]; nlinarith) e
    have hle2 : (m : ℝ) * (C * (((m * deg x : ℕ) + 1 : ℝ) ^ e) * B ^ (m * deg x)) ≤
        (m + 1 : ℝ) * (C * ((deg x : ℝ) ^ e * (m + 1 : ℝ) ^ e) * (B ^ deg x) ^ m) := by
      rw [show B ^ (m * deg x) = (B ^ deg x) ^ m by rw [mul_comm, pow_mul]]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly_pow hC) (pow_nonneg (pow_nonneg hB_pos.le _) _))
        (by positivity) (by positivity)
    exact (hle1.trans hle2).trans_eq (by rw [pow_succ]; ring)
  have hspec := Dwork.norm_le_of_sum_pow_le
    (fun u : Fin (2 * k) → Fin d ↦ ∏ r : Fin (2 * k), α x (u r))
    (pow_pos hB_pos (deg x)) (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) e)) (e + 1) hpow_bd
    (fun _ ↦ j)
  rwa [show ‖∏ _r : Fin (2 * k), α x j‖ = ‖α x j‖ ^ (2 * k) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow],
    show B ^ deg x = (q : ℝ) ^ (((k : ℝ) * (w : ℝ) + 1) * (deg x : ℝ)) by
      simp only [B, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]] at hspec

end EvenMomentEulerProducts

/-! ### 3. Rankin–Selberg `2k → ∞` Limit and Symplectic Self-Duality Purity -/

section RankinSelbergPurity

/-- **Deligne $2k \to \infty$ Rankin–Selberg Limit**: uniform even-moment bounds
$\|z\|^{2k} \le q^{(k w + 1) \deg}$ across all $k \ge 1$ imply $\|z\| \le q^{(w/2) \deg}$. -/
theorem norm_le_of_forall_even_moment_bound {q deg : ℕ} (hq : 1 ≤ q) (w : ℤ) {z : ℂ}
    (hbd : ∀ k : ℕ, 1 ≤ k →
      ‖z‖ ^ (2 * k) ≤ (q : ℝ) ^ (((k : ℝ) * (w : ℝ) + 1) * (deg : ℝ))) :
    ‖z‖ ≤ (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ‖z‖ ≤ (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ) + ((deg : ℝ) / (k : ℝ)) / 2) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h2k_pos : (0 : ℝ) < (2 * (k : ℝ)) := by positivity
    have hpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg z) (2 * k)) (hbd k hk)
      (inv_nonneg.mpr h2k_pos.le)
    rw [show (‖z‖ ^ (2 * k)) ^ (2 * (k : ℝ))⁻¹ = ‖z‖ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), Nat.cast_mul, Nat.cast_ofNat,
          mul_inv_cancel₀ h2k_pos.ne', Real.rpow_one],
      ← Real.rpow_mul hq_pos.le,
      show (((k : ℝ) * (w : ℝ) + 1) * (deg : ℝ)) * (2 * (k : ℝ))⁻¹ =
        ((w : ℝ) / 2) * (deg : ℝ) + ((deg : ℝ) / (k : ℝ)) / 2 by field_simp [hk_pos.ne']] at hpow
    exact hpow
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ) + ((deg : ℝ) / (k : ℝ)) / 2))
      Filter.atTop (𝓝 ((q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ)))) :=
    (Real.continuousAt_const_rpow hq_pos.ne').tendsto.comp <| by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_div_atTop_nhds_zero_nat (deg : ℝ)).div_const (2 : ℝ))
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hstep⟩)

/-- **Symplectic Similitude Eigenvalue Pairing**: for any symplectic similitude $F : E \simeq_K E$
of multiplier $\lambda$ on a finite-dimensional nondegenerate alternating space $(E, \omega)$,
every eigenvalue $\alpha$ of $F$ is nonzero and $\lambda \alpha^{-1}$ is also an eigenvalue of
$F$. -/
theorem symplecticSimilitude_eigenvalue_duality {K : Type u} {E : Type v} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {ω : BilinForm K E} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) {F : E ≃ₗ[K] E} {lam : K}
    (hSim : IsSymplecticSimilitude ω F lam) {α : K}
    (hα : Module.End.HasEigenvalue F.toLinearMap α) :
    α ≠ 0 ∧ Module.End.HasEigenvalue F.toLinearMap (lam * α⁻¹) := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
  obtain ⟨v, hv, hv0⟩ := hα
  rw [Module.End.mem_eigenspace_iff] at hv
  have hα0 : α ≠ 0 := fun h0 ↦ hv0 <| F.injective (by simpa [h0] using hv)
  refine ⟨hα0, ?_⟩
  let T : Module.End K E := F.toLinearMap - (lam * α⁻¹) • LinearMap.id
  have horth : ∀ u : E, ω (T u) v = 0 := fun u ↦ by
    have hv_eq : v = α⁻¹ • F v := by
      change v = α⁻¹ • F.toLinearMap v; rw [hv, smul_smul, inv_mul_cancel₀ hα0, one_smul]
    have h1 : ω (F u) v = α⁻¹ * (lam * ω u v) := by
      conv_lhs => rw [hv_eq]
      rw [ω.smul_right, hSim u v]
    change ω (F u - (lam * α⁻¹) • u) v = 0; rw [ω.sub_left, ω.smul_left, h1]; ring
  have hnot_surj : ¬ Function.Surjective T := fun hsurj ↦ hv0 <| hNondeg.1 v fun w ↦ by
    obtain ⟨u, rfl⟩ := hsurj w; exact hAlt.isRefl _ _ (horth u)
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  exact fun hbot ↦ hnot_surj (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hbot))

/-- **Exact Weight-`w` Purity from Upper Bounds and Symplectic Self-Duality**: if every
$\alpha_j$ satisfies $\|\alpha_j\| \le q^{(w/2) \deg}$ and the tuple is closed under
$z \mapsto q^{w \deg} z^{-1}$, then every $\alpha_j$ (and every root of
$\prod_j (X - \alpha_j)$) has exact modulus $q^{(w/2) \deg}$ and squared modulus $q^{w \deg}$. -/
theorem exact_weight_purity_of_upper_and_symplectic_duality {d q deg : ℕ} (hq : 1 ≤ q) (w : ℤ)
    {α : Fin d → ℂ} (hup : ∀ j : Fin d, ‖α j‖ ≤ (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ)))
    (hdual : ∀ j : Fin d, ∃ j' : Fin d,
      α j * α j' = (((q : ℝ) ^ ((w : ℝ) * (deg : ℝ)) : ℝ) : ℂ)) :
    (∀ j : Fin d, ‖α j‖ = (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ))) ∧
    (∀ j : Fin d, ‖α j‖ ^ 2 = (q : ℝ) ^ ((w : ℝ) * (deg : ℝ))) ∧
    (∀ z : ℂ, (∏ j : Fin d, (Polynomial.X - Polynomial.C (α j))).IsRoot z →
      ‖z‖ = (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let M : ℝ := (q : ℝ) ^ (((w : ℝ) / 2) * (deg : ℝ))
  have hM_sq : M * M = (q : ℝ) ^ ((w : ℝ) * (deg : ℝ)) := by
    simp only [M, ← Real.rpow_add hq_pos]; congr 1; ring
  have hexact : ∀ j : Fin d, ‖α j‖ = M := fun j ↦ by
    obtain ⟨j', hj'⟩ := hdual j
    have hprod_norm : ‖α j‖ * ‖α j'‖ = M * M := by
      rw [← norm_mul, hj', Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _), hM_sq]
    exact le_antisymm (hup j) (le_of_mul_le_mul_right
      (hprod_norm ▸ mul_le_mul_of_nonneg_left (hup j') (norm_nonneg _))
      (Real.rpow_pos_of_pos hq_pos _))
  refine ⟨hexact, fun j ↦ by rw [hexact j, sq, hM_sq], fun z hz ↦ ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, _, hj⟩ := hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  rw [hj, hexact j]

/-- **Deligne Symplectic Moment-Method End-to-End Purity Theorem (*Weil I*, §§5–6)**:
combining big symplectic monodromy & Deligne §3 coinvariant weight $q^{k w + 1}$ (Sec. 1),
Vivanti–Pringsheim moment bounds (Sec. 2), and the $2k \to \infty$ limit with duality (Sec. 3).
Here `hrat` supplies the external trace/duality rationality linking `(E^{⊗ 2k})_H` to `Z_{2k}`. -/
theorem deligne_symplectic_moment_purity_end_to_end {E : Type v} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {ω : BilinForm ℂ E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate)
    {S : Set E} (hIrr : ActsIrreducibly (spTransvectionSubgroupOn ω hAlt S))
    {F_glob : E ≃ₗ[ℂ] E} {μ : ℂ} (hμ : μ ≠ 0) (hSim : IsSymplecticSimilitude ω F_glob (μ ^ 2))
    {I : Type*} {d q : ℕ} (hq : 1 ≤ q) (w : ℤ)
    (hlam_norm : ‖μ ^ 2‖ = (q : ℝ) ^ (w : ℝ))
    {deg : I → ℕ} (hdeg : ∀ x : I, 1 ≤ deg x)
    (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) {α : I → Fin d → ℂ}
    (hreal : ∀ (x : I) (m : ℕ), 1 ≤ m → (∑ j : Fin d, α x j ^ m).im = 0)
    (hdual : ∀ (x : I) (j : Fin d), ∃ j' : Fin d,
      α x j * α x j' = (((q : ℝ) ^ ((w : ℝ) * (deg x : ℝ)) : ℝ) : ℂ))
    (hrat : ∀ k : ℕ, 1 ≤ k → ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
      (Q : PowerSeries ℂ) * globalMomentEulerProduct deg α hfin k = (P : PowerSeries ℂ) ∧
      ∀ r : ℝ, 0 ≤ r → r < (q : ℝ) ^ (-((k : ℝ) * (w : ℝ) + 1)) → Q.eval (r : ℂ) ≠ 0) :
    let H := spTransvectionSubgroupOn ω hAlt S
    H = ⊤ ∧
    (∀ (k : ℕ) (hH : H = ⊤) (β : ℂ),
      Module.End.HasEigenvalue ((q : ℂ) • tensorPowCoinvMap hH hSim (2 * k)) β →
        ‖β‖ = (q : ℝ) ^ ((k : ℝ) * (w : ℝ) + 1)) ∧
    (∀ (x : I) (j : Fin d), ‖α x j‖ = (q : ℝ) ^ (((w : ℝ) / 2) * (deg x : ℝ))) ∧
    (∀ (x : I) (z : ℂ), (∏ j : Fin d, (Polynomial.X - Polynomial.C (α x j))).IsRoot z →
      ‖z‖ = (q : ℝ) ^ (((w : ℝ) / 2) * (deg x : ℝ))) := by
  have hup : ∀ (x : I) (j : Fin d), ‖α x j‖ ≤ (q : ℝ) ^ (((w : ℝ) / 2) * (deg x : ℝ)) :=
    fun x j ↦ norm_le_of_forall_even_moment_bound hq w fun k hk ↦ by
      obtain ⟨P, Q, hQ0, hcop, hEq, hreal_Q⟩ := hrat k hk
      exact (norm_pow_two_mul_le_of_rational_eulerProduct hdeg hreal hfin hq w k P Q hQ0 hcop hEq
        hreal_Q).2 x j
  exact ⟨(kazhdanMargulis_spTransvectionSubgroupOn_eq_top hAlt hNondeg hIrr).2,
    fun k hH β hβ ↦ (deligne_weilI_sec3_twisted_coinv_purity hH hμ hSim k (RingHom.id ℂ) hq w
      (by simp) hlam_norm).1 β hβ,
    fun x j ↦ (exact_weight_purity_of_upper_and_symplectic_duality hq w (hup x) (hdual x)).1 j,
    fun x z hz ↦
      (exact_weight_purity_of_upper_and_symplectic_duality hq w (hup x) (hdual x)).2.2 z hz⟩

end RankinSelbergPurity

/-! ### 4. Concrete `d = 2` Realizations and Drop-One Sharpness Refutations -/

section ConcreteRealizationsAndSharpness

/-- **Concrete `d = 2` (`Sp₂ = SL₂`) Realization**: on `ℂ²` with `stdSymplecticForm 1 ℂ`, the
elementary transvections along `e₀, f₀` generate all of `Sp₂(ℂ)`, `√q • id` is a weight-`1`
symplectic similitude acting on `((ℂ²)^{⊗ 2k})_{Sp₂}` by `q^k`, and the conjugate Frobenius pair
`{√q e^{±iθ}}` has real power sums, nonnegative `2k`-th moments, symplectic self-duality, and
exact weight-`1` Weil purity `‖α‖ = q^{1/2}`. -/
theorem sl2_symplecticMomentPurity_realization {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) :
    let ω₂ := stdSymplecticForm 1 ℂ
    let hAlt := stdSymplecticForm_isAlt 1 ℂ
    let e₀ : (Fin 1 ⊕ Fin 1) → ℂ := Pi.single (Sum.inl 0) 1
    let f₀ : (Fin 1 ⊕ Fin 1) → ℂ := Pi.single (Sum.inr 0) 1
    let H := spTransvectionSubgroupOn ω₂ hAlt ({e₀, f₀} : Set ((Fin 1 ⊕ Fin 1) → ℂ))
    let μ : ℂ := (Real.sqrt q : ℂ)
    let F : ((Fin 1 ⊕ Fin 1) → ℂ) ≃ₗ[ℂ] ((Fin 1 ⊕ Fin 1) → ℂ) :=
      LinearEquiv.smulOfNeZero ℂ ((Fin 1 ⊕ Fin 1) → ℂ) μ
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne')
    let α : Fin 2 → ℂ := ![μ * Complex.exp (Complex.I * θ), μ * Complex.exp (-(Complex.I * θ))]
    ∃ (hH : H = ⊤) (hSim : IsSymplecticSimilitude ω₂ F (μ ^ 2)),
      (∀ k : ℕ, tensorPowCoinvMap hH hSim (2 * k) =
        ((q : ℂ) ^ k) • (LinearMap.id : Module.End ℂ (tensorPowCoinv H (2 * k)))) ∧
      (∀ m : ℕ, 1 ≤ m → (∑ j : Fin 2, α j ^ m).im = 0) ∧
      (∀ (k m : ℕ), 1 ≤ m → 0 ≤ (∑ j : Fin 2, α j ^ m).re ^ (2 * k)) ∧
      (∀ j : Fin 2, ∃ j' : Fin 2, α j * α j' = (q : ℂ)) ∧
      (∀ j : Fin 2, ‖α j‖ = (q : ℝ) ^ ((1 : ℝ) / 2)) := by
  intro ω₂ hAlt e₀ f₀ H μ F α
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsq : μ ^ 2 = (q : ℂ) := by
    simp only [μ, ← Complex.ofReal_pow, Real.sq_sqrt hq_pos.le, Complex.ofReal_natCast]
  have hμ_ne : μ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq_pos).ne'
  have hpair : ω₂ e₀ f₀ = -1 := by
    simp [ω₂, e₀, f₀, stdSymplecticForm_apply, Matrix.J, dotProduct, Fintype.sum_sum_type]
  let S₀ : Finset ((Fin 1 ⊕ Fin 1) → ℂ) := {e₀, f₀}
  have hSpan : Submodule.span ℂ (S₀ : Set ((Fin 1 ⊕ Fin 1) → ℂ)) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv : v = v (Sum.inl 0) • e₀ + v (Sum.inr 0) • f₀ := by
      ext i; rcases i with i | i <;> fin_cases i <;> simp [e₀, f₀]
    exact hv ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S₀])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S₀])))
  have hConn : (nonOrthoGraph ω₂ hAlt S₀).Connected := by
    have : Nonempty S₀ := ⟨⟨e₀, by simp [S₀]⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hadj : (nonOrthoGraph ω₂ hAlt S₀).Adj ⟨e₀, by simp [S₀]⟩ ⟨f₀, by simp [S₀]⟩ := by
      simp [nonOrthoGraph_adj_iff, hpair]
    have hmem : ∀ z : S₀, z = ⟨e₀, by simp [S₀]⟩ ∨ z = ⟨f₀, by simp [S₀]⟩ := fun z ↦
      (Finset.mem_insert.mp z.2).elim (fun h ↦ Or.inl (Subtype.ext h))
        (fun h ↦ Or.inr (Subtype.ext (Finset.mem_singleton.mp h)))
    rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl <;>
      first | exact ⟨SimpleGraph.Walk.nil⟩ | exact ⟨hadj.toWalk⟩ | exact ⟨hadj.symm.toWalk⟩
  have hIrr : ActsIrreducibly H :=
    @actsIrreducibly_of_connected_nonOrthoGraph ℂ _ _ _ _
      ⟨0, e₀, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa [e₀] using (congr_fun h (Sum.inl 0)).symm)⟩ ω₂ hAlt
      (stdSymplecticForm_nondegenerate 1 ℂ) S₀ hSpan hConn H fun v hv ↦
        Subgroup.subset_closure ⟨v, by simpa [S₀] using hv, 1, rfl⟩
  have hSim : IsSymplecticSimilitude ω₂ F (μ ^ 2) := fun u v ↦ by
    change ω₂ (μ • u) (μ • v) = μ ^ 2 * ω₂ u v; rw [ω₂.smul_left, ω₂.smul_right, sq, mul_assoc]
  have hreal_ps : ∀ m : ℕ, 1 ≤ m → (∑ j : Fin 2, α j ^ m).im = 0 := fun m _ ↦ by
    rw [Fin.sum_univ_two]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow,
      ← Complex.exp_nat_mul]
    rw [show Complex.exp ((m : ℂ) * -(Complex.I * ↑θ)) =
        starRingEnd ℂ (Complex.exp ((m : ℂ) * (Complex.I * ↑θ))) by
          rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_natCast, Complex.conj_I,
            Complex.conj_ofReal]; ring_nf, ← mul_add, Complex.add_conj]
    simp only [μ, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hdual : ∀ j : Fin 2, ∃ j' : Fin 2, α j * α j' = (q : ℂ) := fun j ↦ by
    have h01 : α 0 * α 1 = (q : ℂ) := by
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show μ * Complex.exp (Complex.I * ↑θ) * (μ * Complex.exp (-(Complex.I * ↑θ))) =
        μ ^ 2 * (Complex.exp (Complex.I * ↑θ) * Complex.exp (-(Complex.I * ↑θ))) by ring,
        hsq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    fin_cases j <;> [exact ⟨1, h01⟩; exact ⟨0, mul_comm (α 1) (α 0) ▸ h01⟩]
  have hnorm : ∀ j : Fin 2, ‖α j‖ = (q : ℝ) ^ ((1 : ℝ) / 2) := fun j ↦ by
    have hμ_norm : ‖μ‖ = (q : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
    fin_cases j
    · change ‖μ * Complex.exp (Complex.I * ↑θ)‖ = _
      rw [norm_mul, hμ_norm, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    · change ‖μ * Complex.exp (-(Complex.I * ↑θ))‖ = _
      rw [norm_mul, hμ_norm,
        show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  exact ⟨(kazhdanMargulis_spTransvectionSubgroupOn_eq_top hAlt
      (stdSymplecticForm_nondegenerate 1 ℂ) hIrr).2, hSim,
    fun k ↦ by rw [deligne_weilI_sec3_coinv_scalar _ hμ_ne hSim k, hsq],
    hreal_ps, fun k m hm ↦ (powerSum_even_pow_nonneg hreal_ps k hm).2, hdual, hnorm⟩

/-- **Sharpness Refutation (a) — Dropping Symplectic Self-Duality**: for any $q \ge 2$, the tuple
$\alpha = (1, 1)$ has real power sums and satisfies every $2k$-th moment bound for $w = 1$, yet
fails exact weight-$1$ purity $\|\alpha_0\| = q^{1/2}$ and fails symplectic self-duality. -/
theorem nonSelfDual_upperBound_not_pure {q : ℕ} (hq : 2 ≤ q) :
    let α : Fin 2 → ℂ := ![1, 1]
    (∀ m : ℕ, 1 ≤ m → (∑ j : Fin 2, α j ^ m).im = 0) ∧
    (∀ (k : ℕ) (j : Fin 2), 1 ≤ k → ‖α j‖ ^ (2 * k) ≤ (q : ℝ) ^ ((k : ℝ) * (1 : ℤ) + 1)) ∧
    (∀ j : Fin 2, ‖α j‖ ≤ (q : ℝ) ^ (((1 : ℤ) : ℝ) / 2)) ∧
    ‖α 0‖ ≠ (q : ℝ) ^ (((1 : ℤ) : ℝ) / 2) ∧
    (∀ j' : Fin 2, α 0 * α j' ≠ (q : ℂ)) := by
  intro α
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hnorm1 : ∀ j : Fin 2, ‖α j‖ = 1 := fun j ↦ by fin_cases j <;> simp [α]
  refine ⟨fun m _ ↦ by simp [α, Fin.sum_univ_two],
    fun k j hk ↦ by
      rw [hnorm1 j, one_pow]; exact Real.one_le_rpow hq1.le (by push_cast; positivity),
    fun j ↦ by rw [hnorm1 j]; exact Real.one_le_rpow hq1.le (by norm_num),
    by rw [hnorm1 0]; exact (Real.one_lt_rpow hq1 (by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ) / 2)).ne,
    fun j' ↦ by
      fin_cases j' <;> change (1 : ℂ) * 1 ≠ (q : ℂ) <;> rw [mul_one] <;>
        exact_mod_cast (by omega : 1 ≠ q)⟩

/-- **Sharpness Refutation (b) — Dropping Real Traces / Nonnegativity**: a purely imaginary
eigenvalue $\alpha_0 = i$ gives $(\sum \alpha_j)^2 = -1 < 0$; correspondingly,
$(1 + t^2)^{-1} = \sum_{m \ge 0} (-1)^m t^{2m}$ has alternating coefficients ($c_2 = -1 < 0$),
no real poles on $[0, \infty)$, yet complex poles at $t = \pm i$ on the unit circle $\|t\| = 1$. -/
theorem imaginaryTrace_vivantiPringsheim_refutation :
    let α : Fin 1 → ℂ := ![Complex.I]
    let P : Polynomial ℂ := 1
    let Q : Polynomial ℂ := 1 + Polynomial.X ^ 2
    let c : ℕ → ℝ := fun n ↦ if 2 ∣ n then (-1 : ℝ) ^ (n / 2) else 0
    (∑ j : Fin 1, α j ^ 1) ^ 2 = -1 ∧
    Q.coeff 0 = 1 ∧
    IsCoprime P Q ∧
    (Q : PowerSeries ℂ) * PowerSeries.mk (fun n ↦ (c n : ℂ)) = (P : PowerSeries ℂ) ∧
    c 2 < 0 ∧
    (∀ r : ℝ, 0 ≤ r → Q.eval (r : ℂ) ≠ 0) ∧
    Q.eval Complex.I = 0 ∧ Q.eval (-Complex.I) = 0 ∧ ‖Complex.I‖ = 1 := by
  intro α P Q c
  refine ⟨by simp [α], by simp [Q, Polynomial.coeff_X_pow], isCoprime_one_left, ?_,
    by norm_num [c], fun r _ h0 ↦ ?_, by simp [Q], by simp [Q], Complex.norm_I⟩
  · ext n
    simp only [P, Q, c, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, add_mul, one_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
    rcases n with _ | _ | m
    · simp [PowerSeries.coeff_X_pow_mul']
    · simp [PowerSeries.coeff_X_pow_mul']
    · rw [PowerSeries.coeff_X_pow_mul' (p := PowerSeries.mk _)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, le_add_iff_nonneg_left, zero_le,
        PowerSeries.coeff_mk, show m + 2 - 2 = m from Nat.add_sub_cancel m 2]
      have hdvd : 2 ∣ m + 2 ↔ 2 ∣ m := Nat.dvd_add_self_right
      by_cases hm : 2 ∣ m
      · have hm2 : 2 ∣ m + 2 := hdvd.mpr hm
        simp only [hm, hm2, ↓reduceIte, Nat.add_div_right m (by norm_num : 0 < 2), pow_succ]
        push_cast; ring
      · simp [hm, show ¬ 2 ∣ m + 2 from fun h ↦ hm (hdvd.mp h)]
  · simp only [Q, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre; nlinarith

end ConcreteRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity
