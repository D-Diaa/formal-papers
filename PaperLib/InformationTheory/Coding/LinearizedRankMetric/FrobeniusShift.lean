/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.LinearizedRankMetric.Equivalence

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Frobenius-Shift Sums, Dimension Invariants, and Gabidulin / Twisted Gabidulin Codes

This module develops left Galois shifts `τ(C) = {τ ∘ f | f ∈ C}`, cumulative Frobenius-shift
subspaces `S_{i+1}^σ(C) = ∑_{j=0}^i σ^j(C)`, equivalence invariance of shift-sum dimensions for
`L`-linear rank-metric codes, and the dimension and shift-sequence properties of Gabidulin and
twisted Gabidulin codes. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LinearizedRankMetric.galShift`: the left Galois shift `τ(C) = {τ ∘ f | f ∈ C}` of an
  `L`-submodule `C ≤ End_K(L)` by `τ ∈ Gal(L / K)`.
* `LinearizedRankMetric.sigmaSum`: the cumulative Frobenius-shift sum `∑_{j=0}^i σ^j(C)`.
* `LinearizedRankMetric.sigmaSumSeq`: the Frobenius-shift dimension invariant
  `dim_L (sigmaSum σ C i)`.
* `LinearizedRankMetric.gabidulinCode`: the `k`-dimensional Gabidulin code `G_{k, σ}` spanned over
  `L` by `ev_σ(σ^{[0]}), ..., ev_σ(σ^{[k-1]})`.
* `LinearizedRankMetric.twistedGabidulinPoly`, `LinearizedRankMetric.twistedGabidulinCode`:
  twisted Gabidulin `σ`-polynomials and the `k`-dimensional twisted Gabidulin code `H_{k, σ}(η, 0)`.

## Main results

* `LinearizedRankMetric.galShift_one`, `LinearizedRankMetric.galShift_mul`,
  `LinearizedRankMetric.galShift_iSup`, `LinearizedRankMetric.galShift_sup`,
  `LinearizedRankMetric.finrank_galShift`, `LinearizedRankMetric.galShift_span`: Galois-action,
  distributivity, span, and dimension-preservation properties of `galShift`.
* `LinearizedRankMetric.sigmaSum_zero`, `LinearizedRankMetric.sigmaSum_succ`,
  `LinearizedRankMetric.sigmaSumSeq_zero`: base values and recurrence relations for `sigmaSum`
  and `sigmaSumSeq`.
* `LinearizedRankMetric.exists_algEquiv_image_eq_galShift`: left-multiplier reduction showing that
  if `f₁ ∘ C` is closed under left `L`-multiplication for `f₁ ∈ GL_K(L)`, then `f₁ ∘ C = τ(C)`
  for some `τ ∈ Gal(L / K)`.
* `LinearizedRankMetric.areEquivalentCodes_galShift_sum_of_submodule`,
  `LinearizedRankMetric.sigmaSumSeq_eq_of_areEquivalentCodes`: equivalence invariance of
  Frobenius-shift sums and their dimension sequences over finite fields.
* `LinearizedRankMetric.finrank_gabidulinCode`, `LinearizedRankMetric.sigmaSum_gabidulinCode`,
  `LinearizedRankMetric.sigmaSumSeq_gabidulinCode`: dimension and Frobenius-shift sequence
  `k + i` of Gabidulin codes.
* `LinearizedRankMetric.finrank_twistedGabidulinCode`,
  `LinearizedRankMetric.sigmaSum_twistedGabidulinCode_pos`,
  `LinearizedRankMetric.sigmaSumSeq_twistedGabidulinCode`,
  `LinearizedRankMetric.not_areEquivalentCodes_twistedGabidulin_gabidulin`: dimension `k`, shifted
  sequence `k + i + 1` for `i ≥ 1`, and resulting non-equivalence to `gabidulinCode` for
  `2 ≤ k ≤ [L : K] - 2` and `η ≠ 0`.
* `LinearizedRankMetric.exists_galShift_areEquivalentCodes_gf4`,
  `LinearizedRankMetric.exists_sigmaSumSeq_not_areEquivalentCodes_gf4`,
  `LinearizedRankMetric.exists_sigmaSumSeq_gabidulinCode_gf4`: concrete witnesses over `F_4 / F_2`.

## References

* P. Delsarte, "Bilinear forms over a finite field, with applications to coding theory",
  *J. Combin. Theory Ser. A* **25** (1978), 226–241, `doi:10.1016/0097-3165(78)90015-8`.
* G. Lunardon, R. Trombetti, and Y. Zhou, "Generalized twisted Gabidulin codes",
  *J. Combin. Theory Ser. A* **159** (2018), 79–106, `doi:10.1016/j.jcta.2018.05.004`.
* J. Sheekey, "MRD codes: constructions and connections", in *Combinatorics and Finite Fields:
  Difference Sets, Polynomials, Pseudorandomness and Applications*, De Gruyter (2019), 255–286,
  `doi:10.1515/9783110642094-013`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, Cambridge University Press (1996), `doi:10.1017/CBO9780511525926`.

## Tags

rank-metric codes, linearized polynomials, Frobenius shift, Gabidulin code, twisted Gabidulin code
-/

public section

namespace LinearizedRankMetric

/-! ### 1. Frobenius-Shift Sums and Dimension Invariants -/

section FrobeniusShiftInvariants

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The left Galois shift $\tau(C) = \{ \tau \circ f \mid f \in C \}$ of an $L$-submodule
$C \le \mathrm{End}_K(L)$ by $\tau \in \mathrm{Gal}(L / K)$. -/
@[expose] def galShift (τ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) :
    Submodule L (L →ₗ[K] L) where
  carrier := { T : L →ₗ[K] L | ∃ f ∈ C, T = τ.toLinearMap ∘ₗ f }
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, C.add_mem hf hg, by rw [LinearMap.comp_add]⟩
  zero_mem' := ⟨0, C.zero_mem, by rw [LinearMap.comp_zero]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    refine ⟨τ.symm c • f, C.smul_mem (τ.symm c) hf, ?_⟩
    ext x
    simp [Algebra.smul_def]

/-- Membership characterization for `LinearizedRankMetric.galShift`. -/
theorem mem_galShift (τ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) (T : L →ₗ[K] L) :
    T ∈ galShift τ C ↔ ∃ f ∈ C, T = τ.toLinearMap ∘ₗ f :=
  Iff.rfl

/-- Shifting by the identity automorphism fixes $C$. -/
@[simp]
theorem galShift_one (C : Submodule L (L →ₗ[K] L)) :
    galShift (1 : L ≃ₐ[K] L) C = C := by
  ext T
  simp only [mem_galShift, AlgEquiv.one_toLinearMap]
  refine ⟨fun ⟨f, hf, heq⟩ ↦ ?_, fun hT ↦ ⟨T, hT, by ext; simp⟩⟩
  have hcomp : ((1 : L →ₗ[K] L) ∘ₗ f) = f := by ext x; simp
  rwa [heq, hcomp]

/-- Left Galois shift is a left group action on $L$-submodules of $\mathrm{End}_K(L)$. -/
theorem galShift_mul (τ₁ τ₂ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) :
    galShift (τ₁ * τ₂) C = galShift τ₁ (galShift τ₂ C) := by
  ext T
  simp only [mem_galShift]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨τ₂.toLinearMap ∘ₗ f, ⟨f, hf, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, rfl⟩

private def galShiftSemilinearMap (τ : L ≃ₐ[K] L) :
    (L →ₗ[K] L) →ₛₗ[τ.toRingHom] (L →ₗ[K] L) where
  toFun f := τ.toLinearMap ∘ₗ f
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp [Algebra.smul_def]

private lemma galShift_eq_map (τ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) :
    let : RingHomSurjective τ.toRingHom := ⟨τ.surjective⟩
    galShift τ C = C.map (galShiftSemilinearMap τ) := by
  intro
  ext T
  simp only [mem_galShift, Submodule.mem_map]
  exact ⟨fun ⟨f, hf, heq⟩ ↦ ⟨f, hf, heq.symm⟩, fun ⟨f, hf, heq⟩ ↦ ⟨f, hf, heq.symm⟩⟩

/-- Left Galois shift distributes over arbitrary suprema of $L$-submodules. -/
theorem galShift_iSup {ι : Sort*} (τ : L ≃ₐ[K] L) (C : ι → Submodule L (L →ₗ[K] L)) :
    galShift τ (⨆ i, C i) = ⨆ i, galShift τ (C i) := by
  have : RingHomSurjective τ.toRingHom := ⟨τ.surjective⟩
  simp_rw [galShift_eq_map]
  exact Submodule.map_iSup (galShiftSemilinearMap τ) C

/-- Left Galois shift distributes over binary suprema of $L$-submodules. -/
theorem galShift_sup (τ : L ≃ₐ[K] L) (C₁ C₂ : Submodule L (L →ₗ[K] L)) :
    galShift τ (C₁ ⊔ C₂) = galShift τ C₁ ⊔ galShift τ C₂ := by
  have : RingHomSurjective τ.toRingHom := ⟨τ.surjective⟩
  simp_rw [galShift_eq_map]
  exact Submodule.map_sup C₁ C₂ (galShiftSemilinearMap τ)

/-- Left Galois shift preserves $L$-dimension. -/
theorem finrank_galShift (τ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) :
    Module.finrank L (galShift τ C) = Module.finrank L C := by
  let e : C ≃+ galShift τ C :=
    { toFun := fun f ↦ ⟨τ.toLinearMap ∘ₗ f.1, ⟨f.1, f.2, rfl⟩⟩
      invFun := fun g ↦ ⟨τ.symm.toLinearMap ∘ₗ g.1, by
        obtain ⟨f, hf, heq⟩ := (mem_galShift τ C g.1).mp g.2
        have hcomp : τ.symm.toLinearMap ∘ₗ (τ.toLinearMap ∘ₗ f) = f := by ext x; simp
        rwa [heq, hcomp]⟩
      left_inv := fun f ↦ Subtype.ext (by ext x; simp)
      right_inv := fun g ↦ Subtype.ext (by ext x; simp)
      map_add' := fun f₁ f₂ ↦ Subtype.ext (by ext x; simp) }
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv τ.toRingEquiv e τ.toRingEquiv.bijective
      fun r m ↦ Subtype.ext (by
        ext x
        change τ (r * m.1 x) = τ r * τ (m.1 x)
        rw [_root_.map_mul τ])).symm

/-- Left Galois shift of a span equals the span of the shifted generators. -/
theorem galShift_span (τ : L ≃ₐ[K] L) (s : Set (L →ₗ[K] L)) :
    galShift τ (Submodule.span L s) =
      Submodule.span L ((fun T : L →ₗ[K] L ↦ τ.toLinearMap ∘ₗ T) '' s) := by
  have : RingHomSurjective τ.toRingHom := ⟨τ.surjective⟩
  rw [galShift_eq_map, Submodule.map_span]
  rfl

/-- The cumulative Frobenius-shift sum $\mathcal{S}_{i+1}^\sigma(C) = \sum_{j=0}^i \sigma^j(C)$
of an $L$-submodule $C \le \mathrm{End}_K(L)$. -/
@[expose] def sigmaSum (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) (i : ℕ) :
    Submodule L (L →ₗ[K] L) :=
  ⨆ j : Fin (i + 1), galShift (σ ^ j.1) C

/-- Unfolding definition of `LinearizedRankMetric.sigmaSum`. -/
theorem sigmaSum_def (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) (i : ℕ) :
    sigmaSum σ C i = ⨆ j : Fin (i + 1), galShift (σ ^ j.1) C :=
  rfl

/-- At index $0$, `sigmaSum σ C 0` equals $C$. -/
@[simp]
theorem sigmaSum_zero (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) :
    sigmaSum σ C 0 = C := by
  change (⨆ j : Fin 1, galShift (σ ^ j.1) C) = C
  rw [iSup_unique]
  simp

/-- Recurrence relation `sigmaSum σ C (i + 1) = sigmaSum σ C i ⊔ galShift σ (sigmaSum σ C i)`. -/
theorem sigmaSum_succ (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) (i : ℕ) :
    sigmaSum σ C (i + 1) = sigmaSum σ C i ⊔ galShift σ (sigmaSum σ C i) := by
  rw [sigmaSum_def, sigmaSum_def, galShift_iSup]
  have hshift : ∀ j : Fin (i + 1), galShift σ (galShift (σ ^ j.1) C) = galShift (σ ^ (j.1 + 1)) C :=
    fun j ↦ by rw [← galShift_mul, ← pow_succ']
  simp_rw [hshift]
  refine le_antisymm (iSup_le fun j ↦ ?_)
    (sup_le
      (iSup_le fun j ↦ le_iSup (fun m : Fin (i + 2) ↦ galShift (σ ^ m.1) C) j.castSucc)
      (iSup_le fun j ↦ le_iSup (fun m : Fin (i + 2) ↦ galShift (σ ^ m.1) C) j.succ))
  cases j using Fin.lastCases with
  | last =>
    exact le_sup_of_le_right (le_iSup (fun j : Fin (i + 1) ↦ galShift (σ ^ (j.1 + 1)) C)
      ⟨i, Nat.lt_succ_self i⟩)
  | cast j =>
    exact le_sup_of_le_left (le_iSup (fun m : Fin (i + 1) ↦ galShift (σ ^ m.1) C) j)

/-- The Frobenius-shift dimension invariant $\dim_L \bigl(\sum_{j=0}^i \sigma^j(C)\bigr)$ of an
$L$-submodule $C \le \mathrm{End}_K(L)$. -/
@[expose] noncomputable def sigmaSumSeq (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L))
    (i : ℕ) : ℕ :=
  Module.finrank L (sigmaSum σ C i)

/-- Unfolding definition of `LinearizedRankMetric.sigmaSumSeq`. -/
theorem sigmaSumSeq_def (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) (i : ℕ) :
    sigmaSumSeq σ C i = Module.finrank L (sigmaSum σ C i) :=
  rfl

/-- At index $0$, `sigmaSumSeq σ C 0` equals $\dim_L C$. -/
@[simp]
theorem sigmaSumSeq_zero (σ : L ≃ₐ[K] L) (C : Submodule L (L →ₗ[K] L)) :
    sigmaSumSeq σ C 0 = Module.finrank L C := by
  rw [sigmaSumSeq_def, sigmaSum_zero]

private lemma exists_eval_equiv_fin [FiniteDimensional K L] (C : Submodule L (L →ₗ[K] L)) :
    ∃ (m : ℕ) (y : Fin m → L),
      Function.Bijective (fun h : C ↦ (fun i : Fin m ↦ (h : L →ₗ[K] L) (y i))) := by
  have : FiniteDimensional K (L →ₗ[K] L) := inferInstance
  have : FiniteDimensional L (L →ₗ[K] L) :=
    Module.Finite.of_restrictScalars_finite K L (L →ₗ[K] L)
  have : FiniteDimensional L C := inferInstance
  suffices ∀ d : ℕ, ∀ D : Submodule L (L →ₗ[K] L), Module.finrank L D = d →
      ∃ (m : ℕ) (y : Fin m → L),
        Function.Bijective (fun h : D ↦ (fun i : Fin m ↦ (h : L →ₗ[K] L) (y i))) from
    this (Module.finrank L C) C rfl
  intro d
  induction d with
  | zero =>
    intro D hd
    have hbot : D = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨0, Fin.elim0, fun h₁ h₂ _ ↦ Subtype.ext ?_,
      fun v ↦ ⟨0, funext fun i ↦ Fin.elim0 i⟩⟩
    have h1 : (h₁ : L →ₗ[K] L) = 0 := (Submodule.mem_bot L).mp (hbot ▸ h₁.2)
    have h2 : (h₂ : L →ₗ[K] L) = 0 := (Submodule.mem_bot L).mp (hbot ▸ h₂.2)
    exact h1.trans h2.symm
  | succ d ih =>
    intro D hd
    have hne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hd; omega
    obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : L, h₀ y₀ ≠ 0 := by
      by_contra! h0
      exact hh₀_ne (LinearMap.ext h0)
    let D' : Submodule L (L →ₗ[K] L) :=
      { carrier := { h ∈ D | h y₀ = 0 }
        add_mem' := fun ha hb ↦ ⟨D.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
        zero_mem' := ⟨D.zero_mem, rfl⟩
        smul_mem' := fun c _ ha ↦ ⟨D.smul_mem c ha.1, by simp [ha.2]⟩ }
    let splitEquiv : (L × ↥D') ≃ₗ[L] ↥D :=
      { toFun := fun p ↦ ⟨(p.1 * (h₀ y₀)⁻¹) • h₀ + p.2.1, D.add_mem (D.smul_mem _ hh₀_mem) p.2.2.1⟩
        invFun := fun h ↦
          let c : L := (h : L →ₗ[K] L) y₀
          (c, ⟨h.1 - (c * (h₀ y₀)⁻¹) • h₀,
            ⟨D.sub_mem h.2 (D.smul_mem _ hh₀_mem), by
              change h.1 y₀ - (h.1 y₀ * (h₀ y₀)⁻¹) * h₀ y₀ = 0
              rw [mul_assoc, inv_mul_cancel₀ hy₀, mul_one, sub_self]⟩⟩)
        left_inv := fun p ↦ by
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change (p.1 * (h₀ y₀)⁻¹) * h₀ y₀ + p.2.1 y₀ = p.1
            rw [mul_assoc, inv_mul_cancel₀ hy₀, mul_one, p.2.2.2, add_zero]
          · have hy : ((p.1 * (h₀ y₀)⁻¹) • h₀ + p.2.1) y₀ = p.1 := by
              change (p.1 * (h₀ y₀)⁻¹) * h₀ y₀ + p.2.1 y₀ = p.1
              rw [mul_assoc, inv_mul_cancel₀ hy₀, mul_one, p.2.2.2, add_zero]
            change ((p.1 * (h₀ y₀)⁻¹) • h₀ + p.2.1) -
                ((((p.1 * (h₀ y₀)⁻¹) • h₀ + p.2.1) y₀) * (h₀ y₀)⁻¹) • h₀ = p.2.1
            rw [hy, add_sub_cancel_left]
        right_inv := fun h ↦ Subtype.ext (add_sub_cancel _ _)
        map_add' := fun p q ↦ by
          ext x
          change ((p.1 + q.1) * (h₀ y₀)⁻¹ * h₀ x) + (p.2.1 x + q.2.1 x) =
            (p.1 * (h₀ y₀)⁻¹ * h₀ x + p.2.1 x) + (q.1 * (h₀ y₀)⁻¹ * h₀ x + q.2.1 x)
          ring
        map_smul' := fun r p ↦ by
          ext x
          change (r * p.1 * (h₀ y₀)⁻¹ * h₀ x) + r * p.2.1 x =
            r * (p.1 * (h₀ y₀)⁻¹ * h₀ x + p.2.1 x)
          ring }
    have hd' : Module.finrank L D' = d := by
      have : Module.Finite L ↥D' := inferInstance
      have : Module.Free L ↥D' := Module.Free.of_divisionRing L ↥D'
      have hfin := splitEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_self, hd] at hfin
      omega
    obtain ⟨m', y', hbij'⟩ := ih D' hd'
    refine ⟨m' + 1, Fin.cons y₀ y', ?_, ?_⟩
    · intro a b hab
      have hab0 : (a : L →ₗ[K] L) y₀ = (b : L →ₗ[K] L) y₀ := congrFun hab 0
      have hab' : (fun i : Fin m' ↦ (a : L →ₗ[K] L) (y' i)) =
          (fun i : Fin m' ↦ (b : L →ₗ[K] L) (y' i)) :=
        funext fun i ↦ congrFun hab i.succ
      have ha_sub : (a : L →ₗ[K] L) - (b : L →ₗ[K] L) ∈ D' :=
        ⟨D.sub_mem a.2 b.2, by change a.1 y₀ - b.1 y₀ = 0; rw [hab0, sub_self]⟩
      have h0' : (⟨(a : L →ₗ[K] L) - (b : L →ₗ[K] L), ha_sub⟩ : D') = 0 :=
        hbij'.1 (funext fun i ↦ by
          change (a : L →ₗ[K] L) (y' i) - (b : L →ₗ[K] L) (y' i) = 0
          rw [congrFun hab' i, sub_self])
      exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0'))
    · intro v
      let u : L →ₗ[K] L := (v 0 * (h₀ y₀)⁻¹) • h₀
      have hu_mem : u ∈ D := D.smul_mem _ hh₀_mem
      have hu0 : u y₀ = v 0 := by
        change (v 0 * (h₀ y₀)⁻¹) * h₀ y₀ = v 0
        rw [mul_assoc, inv_mul_cancel₀ hy₀, mul_one]
      obtain ⟨⟨h', hh'_mem⟩, hh'⟩ := hbij'.2 (fun i : Fin m' ↦ v i.succ - u (y' i))
      refine ⟨⟨u + h', D.add_mem hu_mem hh'_mem.1⟩, funext fun j ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simp [hu0, hh'_mem.2]
      | succ i =>
        have hi := congrFun hh' i
        change h' (y' i) = v i.succ - u (y' i) at hi
        change u (y' i) + h' (y' i) = v i.succ
        rw [hi, add_sub_cancel]

private lemma unit_injective (f : (L →ₗ[K] L)ˣ) : Function.Injective (f : L →ₗ[K] L) := by
  intro a b hab
  have h := congrArg ((f⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) hab
  change ((f⁻¹ * f : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) a =
    ((f⁻¹ * f : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) b at h
  simpa using h

private def multiplierIntermediateField (f₁ : (L →ₗ[K] L)ˣ) : IntermediateField K L where
  carrier := { x : L | ∀ γ : L,
    (f₁ : L →ₗ[K] L) (γ * x) = (f₁ : L →ₗ[K] L) γ * ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) x }
  algebraMap_mem' := fun r γ ↦ by
    have hf₁_one : (f₁ : L →ₗ[K] L) 1 ≠ 0 :=
      fun h0 ↦ one_ne_zero (unit_injective f₁ (h0.trans (map_zero _).symm))
    have h1 : (f₁ : L →ₗ[K] L) (γ * algebraMap K L r) =
        algebraMap K L r * (f₁ : L →ₗ[K] L) γ := by
      rw [mul_comm γ (algebraMap K L r), ← Algebra.smul_def, map_smul, Algebra.smul_def]
    have h2 : (f₁ : L →ₗ[K] L) (algebraMap K L r) =
        algebraMap K L r * (f₁ : L →ₗ[K] L) 1 := by
      have hr : algebraMap K L r = r • (1 : L) := by rw [Algebra.smul_def, mul_one]
      conv_lhs => rw [hr]
      rw [map_smul, Algebra.smul_def]
    rw [h1, h2]
    calc algebraMap K L r * (f₁ : L →ₗ[K] L) γ
        = algebraMap K L r * (f₁ : L →ₗ[K] L) γ *
            (((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) 1) := by
          rw [inv_mul_cancel₀ hf₁_one, mul_one]
      _ = (f₁ : L →ₗ[K] L) γ * ((f₁ : L →ₗ[K] L) 1)⁻¹ *
            (algebraMap K L r * (f₁ : L →ₗ[K] L) 1) := by ring
  zero_mem' := fun γ ↦ by simp
  add_mem' := fun {a b} ha hb γ ↦ by
    rw [mul_add, map_add, map_add, ha γ, hb γ]; ring
  mul_mem' := fun {a b} ha hb γ ↦ by
    rw [← mul_assoc, hb (γ * a), ha γ, hb a]; ring
  inv_mem' := fun {a} ha γ ↦ by
    have hf₁_one : (f₁ : L →ₗ[K] L) 1 ≠ 0 :=
      fun h0 ↦ one_ne_zero (unit_injective f₁ (h0.trans (map_zero _).symm))
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hfa0 : (f₁ : L →ₗ[K] L) a ≠ 0 :=
        fun h0 ↦ ha0 (unit_injective f₁ (h0.trans (map_zero _).symm))
      have h1 := ha a⁻¹
      rw [inv_mul_cancel₀ ha0] at h1
      have h2 := ha (γ * a⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one] at h2
      apply mul_right_cancel₀ hfa0
      calc (f₁ : L →ₗ[K] L) (γ * a⁻¹) * (f₁ : L →ₗ[K] L) a
          = (f₁ : L →ₗ[K] L) (γ * a⁻¹) * (((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) 1) *
              (f₁ : L →ₗ[K] L) a := by
            rw [inv_mul_cancel₀ hf₁_one, mul_one]
        _ = (f₁ : L →ₗ[K] L) (γ * a⁻¹) * ((f₁ : L →ₗ[K] L) 1)⁻¹ *
              (f₁ : L →ₗ[K] L) a * (f₁ : L →ₗ[K] L) 1 := by ring
        _ = (f₁ : L →ₗ[K] L) γ * (f₁ : L →ₗ[K] L) 1 := by rw [← h2]
        _ = (f₁ : L →ₗ[K] L) γ *
              ((f₁ : L →ₗ[K] L) a⁻¹ * ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) a) := by
            rw [← h1]
        _ = (f₁ : L →ₗ[K] L) γ * ((f₁ : L →ₗ[K] L) 1)⁻¹ *
              (f₁ : L →ₗ[K] L) a⁻¹ * (f₁ : L →ₗ[K] L) a := by ring

private noncomputable def multiplierAlgHom (f₁ : (L →ₗ[K] L)ˣ) :
    multiplierIntermediateField f₁ →ₐ[K] L where
  toFun := fun x ↦ ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) x.1
  map_one' :=
    inv_mul_cancel₀ (fun h0 ↦ one_ne_zero (unit_injective f₁ (h0.trans (map_zero _).symm)))
  map_mul' := fun x y ↦ by
    change ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) (x.1 * y.1) =
      (((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) x.1) *
        (((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) y.1)
    rw [y.2 x.1]; ring
  map_zero' := by simp
  map_add' := fun x y ↦ by
    change ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) (x.1 + y.1) =
      ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) x.1 +
        ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) y.1
    rw [map_add, mul_add]
  commutes' := fun r ↦ by
    have hf₁_one : (f₁ : L →ₗ[K] L) 1 ≠ 0 :=
      fun h0 ↦ one_ne_zero (unit_injective f₁ (h0.trans (map_zero _).symm))
    change ((f₁ : L →ₗ[K] L) 1)⁻¹ * (f₁ : L →ₗ[K] L) (algebraMap K L r) = algebraMap K L r
    have hr : algebraMap K L r = r • (1 : L) := by rw [Algebra.smul_def, mul_one]
    conv_lhs => rw [hr]
    rw [map_smul, Algebra.smul_def, mul_left_comm, inv_mul_cancel₀ hf₁_one, mul_one]

/-- **Key left-multiplier lemma**: if $C \le \mathrm{End}_K(L)$ is an $L$-submodule and
$f_1 \in \mathrm{GL}_K(L)$ satisfies that $f_1 \circ C$ is closed under left $L$-multiplication,
then there exists $\tau \in \mathrm{Gal}(L / K)$ such that $f_1 \circ C = \tau(C)$. -/
theorem exists_algEquiv_image_eq_galShift [FiniteDimensional K L] [IsGalois K L]
    (C : Submodule L (L →ₗ[K] L)) (f₁ : (L →ₗ[K] L)ˣ)
    (hclosed : ∀ c : L, ∀ g ∈ C, ∃ g' ∈ C, c • ((f₁ : L →ₗ[K] L) ∘ₗ g) = (f₁ : L →ₗ[K] L) ∘ₗ g') :
    ∃ τ : L ≃ₐ[K] L,
      ((fun g : L →ₗ[K] L ↦ (f₁ : L →ₗ[K] L) ∘ₗ g) '' (C : Set (L →ₗ[K] L))) =
        (galShift τ C : Set (L →ₗ[K] L)) := by
  by_cases hC : C = ⊥
  · refine ⟨1, ?_⟩
    subst hC
    ext T
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_bot, galShift_one]
    exact ⟨fun ⟨g, hg, heq⟩ ↦ by subst hg heq; exact LinearMap.comp_zero _,
      fun hT ↦ ⟨0, rfl, by rw [hT, LinearMap.comp_zero]⟩⟩
  -- Step 1: Extract a finite evaluation coordinate system `(y, g)` on `C`.
  obtain ⟨m, y, hbij⟩ := exists_eval_equiv_fin C
  let evFun : C →ₗ[L] (Fin m → L) :=
    { toFun := fun h i ↦ (h : L →ₗ[K] L) (y i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ev : C ≃ₗ[L] (Fin m → L) := LinearEquiv.ofBijective evFun hbij
  let g : Fin m → C := fun i ↦ ev.symm (Pi.single i 1)
  have hgy : ∀ i j : Fin m, (g i : L →ₗ[K] L) (y j) = if j = i then 1 else 0 := fun i j ↦ by
    change ev (ev.symm (Pi.single i (1 : L))) j = _
    rw [ev.apply_symm_apply, Pi.single_apply]
  have hexpand : ∀ h : C, (h : L →ₗ[K] L) =
      ∑ i : Fin m, (h : L →ₗ[K] L) (y i) • (g i : L →ₗ[K] L) := by
    intro h
    have hev : ev h = ∑ i : Fin m, (h : L →ₗ[K] L) (y i) • ev (g i) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ev, LinearEquiv.ofBijective_apply,
        evFun, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [show ∀ i : Fin m, (g i : L →ₗ[K] L) (y j) = if j = i then 1 else 0 from
        fun i ↦ hgy i j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    simp_rw [← map_smul] at hev
    rw [← map_sum, ev.injective.eq_iff] at hev
    have hval := congrArg Subtype.val hev
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
  -- Step 2: Show values `g i z` lie in `multiplierIntermediateField f₁`.
  have hf₁_inj := unit_injective f₁
  have hf₁_one : (f₁ : L →ₗ[K] L) 1 ≠ 0 :=
    fun h0 ↦ one_ne_zero (hf₁_inj (h0.trans (map_zero _).symm))
  let u : L := ((f₁ : L →ₗ[K] L) 1)⁻¹
  have hF_mem : ∀ i : Fin m, ∀ z : L,
      (g i : L →ₗ[K] L) z ∈ multiplierIntermediateField f₁ := by
    intro i z γ
    let c : L := (f₁ : L →ₗ[K] L) γ * u
    obtain ⟨h', hh', hceq⟩ := hclosed c (g i : L →ₗ[K] L) (g i).2
    have hcoord : ∀ k : Fin m, (h' : L →ₗ[K] L) (y k) =
        if k = i then ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (c * (f₁ : L →ₗ[K] L) 1) else 0 := by
      intro k
      have hcomp := DFunLike.congr_fun hceq (y k)
      change c * (f₁ : L →ₗ[K] L) ((g i : L →ₗ[K] L) (y k)) =
        (f₁ : L →ₗ[K] L) (h' (y k)) at hcomp
      rw [hgy] at hcomp
      split_ifs with hki
      · subst hki
        simp only [↓reduceIte] at hcomp
        have hinv := congrArg ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) hcomp
        change ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (c * (f₁ : L →ₗ[K] L) 1) =
          ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (h' (y k)) at hinv
        simpa using hinv.symm
      · simp [hki] at hcomp
        exact hf₁_inj (hcomp.symm.trans (map_zero _).symm)
    have hh'_eq : h' =
        ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (c * (f₁ : L →ₗ[K] L) 1) • (g i : L →ₗ[K] L) := by
      have hexp := hexpand ⟨h', hh'⟩
      dsimp only at hexp
      rw [hexp]
      simp [hcoord]
    have hgamma : ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (c * (f₁ : L →ₗ[K] L) 1) = γ := by
      have hc1 : c * (f₁ : L →ₗ[K] L) 1 = (f₁ : L →ₗ[K] L) γ := by
        simp [c, u, mul_assoc, inv_mul_cancel₀ hf₁_one]
      rw [hc1]
      change ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) γ = γ
      simp
    rw [hh'_eq, hgamma] at hceq
    exact (DFunLike.congr_fun hceq z).symm
  -- Step 3: Lift `multiplierAlgHom f₁` across `L / K` and match `f₁ ∘ C` with `galShift τ C`.
  let τ : L ≃ₐ[K] L :=
    AlgEquiv.ofBijective ((multiplierAlgHom f₁).liftNormal L) (AlgHom.normal_bijective K L L _)
  have hτ_gen : ∀ i : Fin m, ∀ z : L,
      τ ((g i : L →ₗ[K] L) z) = u * (f₁ : L →ₗ[K] L) ((g i : L →ₗ[K] L) z) :=
    fun i z ↦ (multiplierAlgHom f₁).liftNormal_commutes L ⟨(g i : L →ₗ[K] L) z, hF_mem i z⟩
  refine ⟨τ, ?_⟩
  ext T
  simp only [Set.mem_image, SetLike.mem_coe, mem_galShift]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh, rfl⟩
    let h' : L →ₗ[K] L :=
      ∑ i : Fin m, τ.symm ((f₁ : L →ₗ[K] L) (h (y i))) • (g i : L →ₗ[K] L)
    refine ⟨h', C.sum_mem fun i _ ↦ C.smul_mem _ (g i).2, ?_⟩
    ext z
    have hz : h z = ∑ i : Fin m, h (y i) * (g i : L →ₗ[K] L) z := by
      simpa using DFunLike.congr_fun (hexpand ⟨h, hh⟩) z
    rw [LinearMap.comp_apply, hz, map_sum]
    simp only [h', LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, AlgEquiv.toLinearMap_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.map_mul τ, τ.apply_symm_apply, hτ_gen, ← mul_assoc, ← hF_mem i z (h (y i))]
  · rintro ⟨h', hh', rfl⟩
    let h : L →ₗ[K] L :=
      ∑ i : Fin m, ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (τ (h' (y i))) • (g i : L →ₗ[K] L)
    refine ⟨h, C.sum_mem fun i _ ↦ C.smul_mem _ (g i).2, ?_⟩
    ext z
    have hz : h' z = ∑ i : Fin m, h' (y i) * (g i : L →ₗ[K] L) z := by
      simpa using DFunLike.congr_fun (hexpand ⟨h', hh'⟩) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_sum]
    simp only [h, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, AlgEquiv.toLinearMap_apply, map_sum, map_mul, hτ_gen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hF_mem i z]
    have hinv : (f₁ : L →ₗ[K] L) (((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (τ (h' (y i)))) =
        τ (h' (y i)) := by
      change ((f₁ * f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (τ (h' (y i))) = τ (h' (y i))
      simp
    rw [hinv, mul_assoc]

private noncomputable def twistRightConjSubmodule (C₂ : Submodule L (L →ₗ[K] L))
    (f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L) : Submodule L (L →ₗ[K] L) where
  carrier := { T : L →ₗ[K] L | ∃ g ∈ C₂, T = conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L) }
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    exact ⟨g₁ + g₂, C₂.add_mem hg₁ hg₂, by rw [conjAut_add, LinearMap.add_comp]⟩
  zero_mem' := ⟨0, C₂.zero_mem, by rw [conjAut_zero, LinearMap.zero_comp]⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    refine ⟨ρ.1.symm c • g, C₂.smul_mem (ρ.1.symm c) hg, ?_⟩
    rw [conjAut_smul, RingEquiv.apply_symm_apply, LinearMap.smul_comp]

private noncomputable def codeEquivSemilinearMap (τ : L ≃ₐ[K] L) (f₂ : (L →ₗ[K] L)ˣ)
    (ρ : BaseAut K L) :
    (L →ₗ[K] L) →ₛₗ[(ρ.1.trans τ.toRingEquiv).toRingHom] (L →ₗ[K] L) where
  toFun := fun g ↦ τ.toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)
  map_add' := fun g₁ g₂ ↦ by simp only [conjAut_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' := fun c g ↦ by
    ext x
    change τ (ρ.1 (c * g (ρ.1.symm ((f₂ : L →ₗ[K] L) x)))) =
      τ (ρ.1 c) * τ (ρ.1 (g (ρ.1.symm ((f₂ : L →ₗ[K] L) x))))
    simp only [map_mul]

/-- **Frobenius-shift sum invariance**: over finite fields $K \subseteq L$, if two $L$-linear
codes $C_1, C_2 \le \mathrm{End}_K(L)$ are code-equivalent, then for any family of Galois
automorphisms $(\tau_j)_{j \in \iota} \subseteq \mathrm{Gal}(L / K)$, the Frobenius-shift sums
$\sum_j \tau_j(C_1)$ and $\sum_j \tau_j(C_2)$ are code-equivalent and have equal $L$-dimension. -/
theorem areEquivalentCodes_galShift_sum_of_submodule [Finite L]
    {ι : Type*} (C₁ C₂ : Submodule L (L →ₗ[K] L))
    (h : AreEquivalentCodes K L (C₁ : Set _) (C₂ : Set _))
    (τs : ι → (L ≃ₐ[K] L)) :
    AreEquivalentCodes K L
        ((⨆ j : ι, galShift (τs j) C₁ : Submodule L (L →ₗ[K] L)) : Set _)
        ((⨆ j : ι, galShift (τs j) C₂ : Submodule L (L →ₗ[K] L)) : Set _) ∧
      Module.finrank L ↥(⨆ j : ι, galShift (τs j) C₁) =
        Module.finrank L ↥(⨆ j : ι, galShift (τs j) C₂) := by
  rcases h with ⟨f₁, f₂, ρ, hC₁⟩
  -- Step 1: Factor `f₁` as a Galois shift `τ` on `C = twistRightConjSubmodule C₂ f₂ ρ`.
  let C := twistRightConjSubmodule C₂ f₂ ρ
  have himgC : ((fun g : L →ₗ[K] L ↦ (f₁ : L →ₗ[K] L) ∘ₗ g) '' (C : Set (L →ₗ[K] L))) =
      (C₁ : Set (L →ₗ[K] L)) := by
    ext T
    simp only [Set.mem_image, SetLike.mem_coe]
    change (∃ g ∈ C, (f₁ : L →ₗ[K] L) ∘ₗ g = T) ↔ T ∈ C₁
    rw [← SetLike.mem_coe, hC₁]
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, heq⟩
      exact ⟨conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L), ⟨g, hg, rfl⟩, heq⟩
  have hclosed : ∀ c : L, ∀ g ∈ C,
      ∃ g' ∈ C, c • ((f₁ : L →ₗ[K] L) ∘ₗ g) = (f₁ : L →ₗ[K] L) ∘ₗ g' := by
    intro c g hg
    have hmem₀ : (f₁ : L →ₗ[K] L) ∘ₗ g ∈ C₁ := by
      rw [← SetLike.mem_coe, ← himgC]
      exact ⟨g, hg, rfl⟩
    have hmem₁ : c • ((f₁ : L →ₗ[K] L) ∘ₗ g) ∈ (C₁ : Set (L →ₗ[K] L)) := C₁.smul_mem c hmem₀
    rw [← himgC] at hmem₁
    obtain ⟨g', hg', heq⟩ := hmem₁
    exact ⟨g', hg', heq.symm⟩
  obtain ⟨τ, hτ⟩ := exists_algEquiv_image_eq_galShift C f₁ hclosed
  have hC₁_eq : C₁ = galShift τ C := SetLike.coe_injective (himgC.symm.trans hτ)
  -- Step 2: Construct the semilinear bijection `Φ` commuting with all Galois shifts `τs j`.
  let σρ : L ≃+* L := ρ.1.trans τ.toRingEquiv
  have : RingHomSurjective σρ.toRingHom := ⟨σρ.surjective⟩
  let Φ := codeEquivSemilinearMap τ f₂ ρ
  let Φinv : (L →ₗ[K] L) → (L →ₗ[K] L) := fun T ↦
    conjAut ρ⁻¹ (τ.symm.toLinearMap ∘ₗ T ∘ₗ ((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L))
  have hΦ_left : ∀ g : L →ₗ[K] L, Φinv (Φ g) = g := fun g ↦ by
    have h1 : τ.symm.toLinearMap ∘ₗ (τ.toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) ∘ₗ
        ((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) = conjAut ρ g := by
      ext x
      change τ.symm (τ (conjAut ρ g (((f₂ * f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x))) =
        conjAut ρ g x
      simp
    change conjAut ρ⁻¹ (τ.symm.toLinearMap ∘ₗ
      (τ.toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) ∘ₗ
      ((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)) = g
    rw [h1, conjAut_inv_conjAut]
  have hΦ_right : ∀ T : L →ₗ[K] L, Φ (Φinv T) = T := fun T ↦ by
    change τ.toLinearMap ∘ₗ conjAut ρ (conjAut ρ⁻¹ (τ.symm.toLinearMap ∘ₗ T ∘ₗ
      ((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L))) ∘ₗ (f₂ : L →ₗ[K] L) = T
    rw [conjAut_conjAut_inv]
    ext x
    change τ (τ.symm (T (((f₂⁻¹ * f₂ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x))) = T x
    simp
  have hcomm_fn : ∀ j : ι, ∀ g : L →ₗ[K] L,
      conjAut ρ ((τs j).toLinearMap ∘ₗ g) = (τs j).toLinearMap ∘ₗ conjAut ρ g := fun j g ↦ by
    ext x
    change ρ.1 ((τs j) (g (ρ.1.symm x))) = (τs j) (ρ.1 (g (ρ.1.symm x)))
    rw [ringEquiv_comm_algEquiv_of_finite ρ.1 (τs j)]
  have hshift_eq : ∀ j : ι, galShift (τs j) C₁ = (galShift (τs j) C₂).map Φ := by
    intro j
    rw [hC₁_eq, ← galShift_mul, algEquiv_comm_of_finite (τs j) τ, galShift_mul]
    ext T
    simp only [mem_galShift, Submodule.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(τs j).toLinearMap ∘ₗ g, ⟨g, hg, rfl⟩, ?_⟩
      change τ.toLinearMap ∘ₗ conjAut ρ ((τs j).toLinearMap ∘ₗ g) ∘ₗ (f₂ : L →ₗ[K] L) =
        τ.toLinearMap ∘ₗ (τs j).toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)
      rw [hcomm_fn j g]
      simp only [LinearMap.comp_assoc]
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
      change τ.toLinearMap ∘ₗ conjAut ρ ((τs j).toLinearMap ∘ₗ g) ∘ₗ (f₂ : L →ₗ[K] L) =
        τ.toLinearMap ∘ₗ (τs j).toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)
      rw [hcomm_fn j g]
      simp only [LinearMap.comp_assoc]
  -- Step 3: Aggregate over `j` to conclude code equivalence and equal `L`-dimension.
  have hsup_eq : (⨆ j : ι, galShift (τs j) C₁) =
      (⨆ j : ι, galShift (τs j) C₂).map Φ := by
    simp_rw [hshift_eq]
    exact (Submodule.map_iSup Φ _).symm
  refine ⟨?_, ?_⟩
  · let uτ : (L →ₗ[K] L)ˣ :=
      { val := τ.toLinearMap
        inv := τ.symm.toLinearMap
        val_inv := by ext x; simp
        inv_val := by ext x; simp }
    refine ⟨uτ, f₂, ρ, ?_⟩
    rw [hsup_eq, Submodule.map_coe]
    rfl
  · rw [hsup_eq]
    let S₂ := ⨆ j : ι, galShift (τs j) C₂
    let e : S₂ ≃+ S₂.map Φ :=
      { toFun := fun m ↦ ⟨Φ m.1, Submodule.mem_map_of_mem m.2⟩
        invFun := fun n ↦ ⟨Φinv n.1, by
          obtain ⟨m, hm, hmn⟩ := Submodule.mem_map.mp n.2
          rw [← hmn, hΦ_left]
          exact hm⟩
        left_inv := fun m ↦ Subtype.ext (hΦ_left m.1)
        right_inv := fun n ↦ Subtype.ext (hΦ_right n.1)
        map_add' := fun m₁ m₂ ↦ Subtype.ext (Φ.map_add m₁.1 m₂.1) }
    exact congrArg Cardinal.toNat
      (rank_eq_of_equiv_equiv σρ e σρ.bijective
        fun r m ↦ Subtype.ext (map_smulₛₗ Φ r m.1)).symm

/-- Over finite fields $K \subseteq L$, code-equivalent $L$-linear codes have identical
Frobenius-shift dimension sequences `sigmaSumSeq σ C₁ i = sigmaSumSeq σ C₂ i`. -/
theorem sigmaSumSeq_eq_of_areEquivalentCodes [Finite L]
    (σ : L ≃ₐ[K] L) {C₁ C₂ : Submodule L (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L (C₁ : Set _) (C₂ : Set _)) (i : ℕ) :
    sigmaSumSeq σ C₁ i = sigmaSumSeq σ C₂ i :=
  (areEquivalentCodes_galShift_sum_of_submodule C₁ C₂ h fun j : Fin (i + 1) ↦ σ ^ j.1).2

end FrobeniusShiftInvariants

/-! ### 2. Gabidulin and Twisted Gabidulin Codes -/

section GabidulinAndTwisted

/-- The $k$-dimensional Gabidulin code $\mathcal{G}_{k, \sigma} \le \mathrm{End}_K(L)$ spanned
over $L$ by the evaluations of $x, x^\sigma, \dots, x^{\sigma^{k-1}}$. -/
@[expose] noncomputable def gabidulinCode (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (k : ℕ) : Submodule L (L →ₗ[K] L) :=
  Submodule.span L
    (Set.range fun i : Fin k ↦ eval (K := K) (L := L) (σ := σ) (frobMonomial (i.1 : ℤ) 1))

section GabidulinAPI

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Unfolding definition of `LinearizedRankMetric.gabidulinCode`. -/
theorem gabidulinCode_def (σ : L ≃ₐ[K] L) (k : ℕ) :
    gabidulinCode K L σ k = Submodule.span L
      (Set.range fun i : Fin k ↦ eval (K := K) (L := L) (σ := σ) (frobMonomial (i.1 : ℤ) 1)) :=
  rfl

private lemma comp_eval_frobMonomial [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) (j : ℕ) (m : ℤ) (a : L) :
    (σ ^ j).toLinearMap ∘ₗ eval (K := K) (L := L) (σ := σ) (frobMonomial m a) =
      eval (K := K) (L := L) (σ := σ) (frobMonomial (m + j) ((σ ^ j) a)) := by
  ext x
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, eval_frobMonomial hσ, map_mul]
  rw [← zpow_natCast σ j, ← AlgEquiv.mul_apply, ← zpow_add, add_comm (j : ℤ) m]

/-- For $k \le [L : K]$, the Gabidulin code $\mathcal{G}_{k, \sigma}$ has $L$-dimension $k$. -/
theorem finrank_gabidulinCode [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : k ≤ Module.finrank K L) :
    Module.finrank L (gabidulinCode K L σ k) = k := by
  let p : Fin k → LinearizedPoly K L σ := fun i ↦ frobMonomial (i.1 : ℤ) (1 : L)
  have hmod : ∀ i : Fin k, (i.1 : ℤ).natMod (Module.finrank K L) = i.1 := fun i ↦ by
    have hi_lt : i.1 < Module.finrank K L := lt_of_lt_of_le i.isLt hk
    rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hi_lt]
  have hp_ne : ∀ i : Fin k, p i ≠ 0 := by
    intro i hi
    have hi_lt : i.1 < Module.finrank K L := lt_of_lt_of_le i.isLt hk
    have hc := congrArg (fun f : LinearizedPoly K L σ ↦ f.coeff ⟨i.1, hi_lt⟩) hi
    simp only [p, coeff_frobMonomial, hmod i, ↓reduceIte, zero_coeff] at hc
    exact one_ne_zero hc
  have hp_disj : Pairwise fun i j : Fin k ↦ Disjoint (sigmaSupp (p i)) (sigmaSupp (p j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [p, mem_sigmaSupp, coeff_frobMonomial, hmod i, hmod j, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hri hrj
    exact hij (Fin.ext (hri.symm.trans hrj))
  have hli : LinearIndependent L (fun i : Fin k ↦ eval (p i)) :=
    (LinearMap.linearIndependent_iff _ (evalLinearEquiv hσ).ker).mpr
      (linearIndependent_of_pairwise_disjoint_sigmaSupp hp_ne hp_disj)
  have hcard := finrank_span_eq_card hli
  rw [Fintype.card_fin] at hcard
  exact hcard

/-- For $1 \le k$ and any $i \in \mathbb{N}$, the Frobenius-shift sum
`sigmaSum σ (gabidulinCode K L σ k) i` equals `gabidulinCode K L σ (k + i)`. -/
theorem sigmaSum_gabidulinCode [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    sigmaSum σ (gabidulinCode K L σ k) i = gabidulinCode K L σ (k + i) := by
  let g : ℕ → (L →ₗ[K] L) := fun m ↦ eval (K := K) (L := L) (σ := σ) (frobMonomial (m : ℤ) 1)
  have hshift : ∀ j : Fin (i + 1),
      galShift (σ ^ j.1) (gabidulinCode K L σ k) =
        Submodule.span L (Set.range fun r : Fin k ↦ g (r.1 + j.1)) := by
    intro j
    rw [gabidulinCode_def, galShift_span]
    congr 1
    ext T
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      refine ⟨r, ?_⟩
      simpa [g, Nat.cast_add] using (comp_eval_frobMonomial hσ j.1 (r.1 : ℤ) 1).symm
    · rintro ⟨r, rfl⟩
      refine ⟨_, ⟨r, rfl⟩, ?_⟩
      simpa [g, Nat.cast_add] using comp_eval_frobMonomial hσ j.1 (r.1 : ℤ) 1
  rw [sigmaSum_def]
  simp_rw [hshift]
  rw [← Submodule.span_iUnion, gabidulinCode_def]
  congr 1
  ext T
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, r, rfl⟩
    exact ⟨⟨r.1 + j.1, by omega⟩, rfl⟩
  · rintro ⟨m, rfl⟩
    by_cases hm : m.1 < k
    · exact ⟨⟨0, Nat.succ_pos i⟩, ⟨m.1, hm⟩, rfl⟩
    · have hj_lt : m.1 - (k - 1) < i + 1 := by omega
      have hr_lt : k - 1 < k := by omega
      refine ⟨⟨m.1 - (k - 1), hj_lt⟩, ⟨k - 1, hr_lt⟩, ?_⟩
      exact congrArg g (by dsimp; omega)

/-- For $1 \le k \le [L : K]$ and $i \le [L : K] - k$, the Gabidulin code satisfies
`sigmaSumSeq σ (gabidulinCode K L σ k) i = k + i`. -/
theorem sigmaSumSeq_gabidulinCode [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k i : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank K L) (hi : i ≤ Module.finrank K L - k) :
    sigmaSumSeq σ (gabidulinCode K L σ k) i = k + i := by
  rw [sigmaSumSeq_def, sigmaSum_gabidulinCode hσ hk1 i, finrank_gabidulinCode hσ (by omega)]

end GabidulinAPI

/-- A twisted Gabidulin $\sigma$-polynomial
$\sum_{i=0}^{k-1} a_i \sigma^i + \eta \sigma^h(a_0) \sigma^k$ (defaulting the twist term to $0$
when $k = 0$). -/
@[expose] noncomputable def twistedGabidulinPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (k : ℕ) (η : L) (h : ℕ) (a : Fin k → L) : LinearizedPoly K L σ :=
  (∑ i : Fin k, frobMonomial (i.1 : ℤ) (a i)) +
    if hk : 0 < k then frobMonomial (k : ℤ) ((σ ^ h) (a ⟨0, hk⟩) * η) else 0

/-- Unfolding formula for `LinearizedRankMetric.twistedGabidulinPoly` when $0 < k$. -/
theorem twistedGabidulinPoly_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : L ≃ₐ[K] L} {k : ℕ} (hk : 0 < k) (η : L) (h : ℕ) (a : Fin k → L) :
    twistedGabidulinPoly σ k η h a =
      (∑ i : Fin k, frobMonomial (i.1 : ℤ) (a i)) +
        frobMonomial (k : ℤ) ((σ ^ h) (a ⟨0, hk⟩) * η) := by
  simp only [twistedGabidulinPoly, hk, ↓reduceDIte]

private noncomputable def twistedGen (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (k : ℕ) (η : L) (i : Fin k) : LinearizedPoly K L σ :=
  if i.1 = 0 then frobMonomial 0 1 + frobMonomial (k : ℤ) η else frobMonomial (i.1 : ℤ) 1

/-- The $k$-dimensional twisted Gabidulin code
$\mathcal{H}_{k, \sigma}(\eta, 0) \le \mathrm{End}_K(L)$ spanned over $L$ by
$\{ x + \eta x^{\sigma^k} \} \cup \{ x^{\sigma^i} \mid 1 \le i < k \}$ for $k \ge 1$
(and $\{0\}$ when $k = 0$). -/
@[expose] noncomputable def twistedGabidulinCode (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (k : ℕ) (η : L) : Submodule L (L →ₗ[K] L) :=
  Submodule.span L (Set.range fun i : Fin k ↦
    eval (K := K) (L := L) (σ := σ)
      (if i.1 = 0 then frobMonomial 0 1 + frobMonomial (k : ℤ) η
        else frobMonomial (i.1 : ℤ) 1))

section TwistedGabidulinAPI

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Unfolding definition of `LinearizedRankMetric.twistedGabidulinCode` for $k \ge 2$. -/
theorem twistedGabidulinCode_def (σ : L ≃ₐ[K] L) {k : ℕ} (hk : 2 ≤ k) (η : L) :
    twistedGabidulinCode K L σ k η =
      Submodule.span L
        ({eval (K := K) (L := L) (σ := σ) (frobMonomial 0 1 + frobMonomial (k : ℤ) η)} ∪
          { T : L →ₗ[K] L | ∃ i : ℕ, 1 ≤ i ∧ i < k ∧
            T = eval (K := K) (L := L) (σ := σ) (frobMonomial (i : ℤ) 1) }) := by
  rw [twistedGabidulinCode]
  congr 1
  ext T
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 = 0
    · left; simp [hi]
    · right; exact ⟨i.1, Nat.one_le_iff_ne_zero.mpr hi, i.isLt, by simp [hi]⟩
  · rintro (rfl | ⟨i, hi1, hik, rfl⟩)
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · have hi0 : i ≠ 0 := by omega
      exact ⟨⟨i, hik⟩, by simp [hi0]⟩

private lemma natMod_natCast_eq {n m : ℕ} (hm : m < n) : (m : ℤ).natMod n = m := by
  rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hm]

/-- For $k < [L : K]$, the twisted Gabidulin code $\mathcal{H}_{k, \sigma}(\eta, 0)$ has
$L$-dimension $k$. -/
theorem finrank_twistedGabidulinCode [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : k + 1 ≤ Module.finrank K L)
    (η : L) :
    Module.finrank L (twistedGabidulinCode K L σ k η) = k := by
  let p := twistedGen K L σ k η
  have hmod0 : (0 : ℤ).natMod (Module.finrank K L) = 0 :=
    natMod_natCast_eq Module.finrank_pos
  have hmodk : (k : ℤ).natMod (Module.finrank K L) = k :=
    natMod_natCast_eq (by omega)
  have hp_ne : ∀ i : Fin k, p i ≠ 0 := by
    intro i hi
    have hi_lt : i.1 < Module.finrank K L := by omega
    have hc := congrArg (fun f : LinearizedPoly K L σ ↦ f.coeff ⟨i.1, hi_lt⟩) hi
    by_cases hi0 : i.1 = 0
    · have hk0 : (0 : ℕ) ≠ k := by omega
      simp only [p, twistedGen, hi0, ↓reduceIte, add_coeff, coeff_frobMonomial,
        hmod0, hmodk, hk0, add_zero, zero_coeff] at hc
      exact one_ne_zero hc
    · simp only [p, twistedGen, hi0, ↓reduceIte, coeff_frobMonomial,
        natMod_natCast_eq hi_lt, ↓reduceIte, zero_coeff] at hc
      exact one_ne_zero hc
  have hp_disj : Pairwise fun i j : Fin k ↦ Disjoint (sigmaSupp (p i)) (sigmaSupp (p j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [p, twistedGen, mem_sigmaSupp] at hri hrj
    split_ifs at hri hrj with hi0 hj0 hj0
    · exact hij (Fin.ext (hi0.trans hj0.symm))
    · simp only [add_coeff, coeff_frobMonomial, hmod0, hmodk] at hri
      simp only [coeff_frobMonomial, natMod_natCast_eq (by omega : j.1 < Module.finrank K L),
        ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hrj
      rw [hrj] at hri
      have hj_ne0 : j.1 ≠ 0 := hj0
      have hj_nek : j.1 ≠ k := j.isLt.ne
      simp [hj_ne0, hj_nek] at hri
    · simp only [coeff_frobMonomial, natMod_natCast_eq (by omega : i.1 < Module.finrank K L),
        ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hri
      simp only [add_coeff, coeff_frobMonomial, hmod0, hmodk] at hrj
      rw [hri] at hrj
      have hi_ne0 : i.1 ≠ 0 := hi0
      have hi_nek : i.1 ≠ k := i.isLt.ne
      simp [hi_ne0, hi_nek] at hrj
    · simp only [coeff_frobMonomial, natMod_natCast_eq (by omega : i.1 < Module.finrank K L),
        natMod_natCast_eq (by omega : j.1 < Module.finrank K L), ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hri hrj
      exact hij (Fin.ext (hri.symm.trans hrj))
  have hli : LinearIndependent L (fun i : Fin k ↦ eval (p i)) :=
    (LinearMap.linearIndependent_iff _ (evalLinearEquiv hσ).ker).mpr
      (linearIndependent_of_pairwise_disjoint_sigmaSupp hp_ne hp_disj)
  have hcard := finrank_span_eq_card hli
  rw [Fintype.card_fin] at hcard
  rw [twistedGabidulinCode]
  exact hcard

private lemma eval_frobMonomial_nat_eq_smul {σ : L ≃ₐ[K] L} (m : ℕ) (c : L) :
    eval (K := K) (L := L) (σ := σ) (frobMonomial (m : ℤ) c) =
      c • eval (K := K) (L := L) (σ := σ) (frobMonomial (m : ℤ) 1) := by
  conv_lhs => rw [← mul_one c]
  rw [← smul_frobMonomial c (m : ℤ) 1, eval_smul]

private lemma sigmaSum_twistedGabidulinCode_one [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : 2 ≤ k)
    {η : L} (hη : η ≠ 0) :
    sigmaSum σ (twistedGabidulinCode K L σ k η) 1 = gabidulinCode K L σ (k + 2) := by
  let g : ℕ → (L →ₗ[K] L) := fun m ↦ eval (K := K) (L := L) (σ := σ) (frobMonomial (m : ℤ) 1)
  have hg_smul : ∀ (m : ℕ) (c : L),
      eval (K := K) (L := L) (σ := σ) (frobMonomial (m : ℤ) c) = c • g m :=
    fun m c ↦ eval_frobMonomial_nat_eq_smul m c
  have hshift1 : ∀ m : ℕ, (σ ^ 1).toLinearMap ∘ₗ g m = g (m + 1) := fun m ↦ by
    simpa [g, Nat.cast_add] using comp_eval_frobMonomial hσ 1 (m : ℤ) 1
  let H : Submodule L (L →ₗ[K] L) := twistedGabidulinCode K L σ k η
  have hgenH : ∀ i : Fin k, eval (twistedGen K L σ k η i) ∈ H := fun i ↦ by
    dsimp only [H]
    rw [twistedGabidulinCode]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hgenS : ∀ i : Fin k, (σ ^ 1).toLinearMap ∘ₗ eval (twistedGen K L σ k η i) ∈
      galShift (σ ^ 1) H := fun i ↦ ⟨_, hgenH i, rfl⟩
  have hsum1 : sigmaSum σ H 1 = H ⊔ galShift (σ ^ 1) H := by
    rw [sigmaSum_succ, sigmaSum_zero, pow_one]
  rw [hsum1]
  refine le_antisymm ?_ ?_
  · -- Step 1: Show `H ⊔ σ(H) ≤ G_{k+2, σ}` by inspecting generators of `H` and `σ(H)`.
    refine sup_le ?_ ?_
    · dsimp only [H]
      rw [twistedGabidulinCode, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      split_ifs with hi0
      · rw [eval_add, hg_smul]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
          (Submodule.smul_mem _ η (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩))
      · exact Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩
    · dsimp only [H]
      rw [twistedGabidulinCode, galShift_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      split_ifs with hi0
      · have hcomp_smul : (σ ^ 1).toLinearMap ∘ₗ (η • g k) =
            (σ ^ 1) η • ((σ ^ 1).toLinearMap ∘ₗ g k) := by
          ext x; simp [Algebra.smul_def]
        have hg0 : eval (K := K) (L := L) (σ := σ) (frobMonomial 0 1) = g 0 := rfl
        rw [eval_add, hg_smul, hg0, LinearMap.comp_add, hcomp_smul, hshift1 0, hshift1 k]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩)
          (Submodule.smul_mem _ ((σ ^ 1) η) (Submodule.subset_span ⟨⟨k + 1, by omega⟩, rfl⟩))
      · rw [hshift1 i.1]
        exact Submodule.subset_span ⟨⟨i.1 + 1, by omega⟩, rfl⟩
  · -- Step 2: Recover every monomial `g m` (`m < k + 2`) in `H ⊔ σ(H)`.
    rw [gabidulinCode_def, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hgk_mem : g k ∈ H ⊔ galShift (σ ^ 1) H := by
      have hk1_ne : (⟨k - 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp; omega
      have hgk1 : g (k - 1) ∈ H := by
        have hs := hgenH ⟨k - 1, by omega⟩
        simp only [twistedGen, hk1_ne, ↓reduceIte] at hs
        exact hs
      have hmem : (σ ^ 1).toLinearMap ∘ₗ g (k - 1) ∈ galShift (σ ^ 1) H := ⟨_, hgk1, rfl⟩
      rw [hshift1 (k - 1), show k - 1 + 1 = k by omega] at hmem
      exact Submodule.mem_sup_right hmem
    by_cases hm0 : m.1 = 0
    · dsimp only
      rw [hm0]
      have h0k : g 0 + η • g k ∈ H := by
        have hs := hgenH ⟨0, by omega⟩
        simp only [twistedGen, ↓reduceIte, eval_add] at hs
        rw [hg_smul k η] at hs
        exact hs
      have hsub := (H ⊔ galShift (σ ^ 1) H).sub_mem (Submodule.mem_sup_left h0k)
        (Submodule.smul_mem (H ⊔ galShift (σ ^ 1) H) η hgk_mem)
      have hg0_mem : g 0 ∈ H ⊔ galShift (σ ^ 1) H := by
        simpa only [add_sub_cancel_right] using hsub
      exact hg0_mem
    · by_cases hmk : m.1 < k
      · have hm_mem : g m.1 ∈ H := by
          have hs := hgenH ⟨m.1, hmk⟩
          simp only [twistedGen, hm0, ↓reduceIte] at hs
          exact hs
        exact Submodule.mem_sup_left hm_mem
      · by_cases hmeq : m.1 = k
        · dsimp only
          rwa [hmeq]
        · have hmk1 : m.1 = k + 1 := by omega
          dsimp only
          rw [hmk1]
          have hg1 : g 1 ∈ H := by
            have hs := hgenH ⟨1, by omega⟩
            simp only [twistedGen, show (⟨1, by omega⟩ : Fin k).1 ≠ 0 from one_ne_zero,
              ↓reduceIte] at hs
            exact hs
          have h1k1 : g 1 + (σ ^ 1) η • g (k + 1) ∈ galShift (σ ^ 1) H := by
            have hs := hgenS ⟨0, by omega⟩
            have hcomp_smul : (σ ^ 1).toLinearMap ∘ₗ (η • g k) =
                (σ ^ 1) η • ((σ ^ 1).toLinearMap ∘ₗ g k) := by
              ext x; simp [Algebra.smul_def]
            have hg0 : eval (K := K) (L := L) (σ := σ) (frobMonomial 0 1) = g 0 := rfl
            simp only [twistedGen, ↓reduceIte, eval_add, LinearMap.comp_add] at hs
            rw [hg_smul k η, hg0, hcomp_smul, hshift1 0, hshift1 k] at hs
            exact hs
          have hsub := (H ⊔ galShift (σ ^ 1) H).sub_mem
            (Submodule.mem_sup_right h1k1) (Submodule.mem_sup_left hg1)
          have hsmul_mem : σ η • g (k + 1) ∈ H ⊔ galShift (σ ^ 1) H := by
            simpa only [pow_one, add_sub_cancel_left] using hsub
          have hση : σ η ≠ 0 := by simp [hη]
          have hfin := Submodule.smul_mem (H ⊔ galShift (σ ^ 1) H) (σ η)⁻¹ hsmul_mem
          have hgk1_mem : g (k + 1) ∈ H ⊔ galShift (σ ^ 1) H := by
            simpa only [smul_smul, inv_mul_cancel₀ hση, one_smul] using hfin
          simpa only [g, Nat.cast_add, Nat.cast_one, SetLike.mem_coe] using hgk1_mem

/-- For $2 \le k$, $\eta \ne 0$, and $1 \le i$, the Frobenius-shift sum
`sigmaSum σ (twistedGabidulinCode K L σ k η) i` equals `gabidulinCode K L σ (k + i + 1)`. -/
theorem sigmaSum_twistedGabidulinCode_pos [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : 2 ≤ k)
    {η : L} (hη : η ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    sigmaSum σ (twistedGabidulinCode K L σ k η) i = gabidulinCode K L σ (k + i + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  induction j with
  | zero => exact sigmaSum_twistedGabidulinCode_one hσ hk hη
  | succ j ih =>
    rw [sigmaSum_succ, ih (Nat.le_add_left 1 j)]
    have h1 := sigmaSum_gabidulinCode hσ (k := k + (j + 1) + 1) (by omega) 1
    rw [sigmaSum_succ, sigmaSum_zero] at h1
    rw [h1]
    congr 1

/-- At index $0$, for $k + 1 \le [L : K]$, the twisted Gabidulin code satisfies
`sigmaSumSeq σ (twistedGabidulinCode K L σ k η) 0 = k`. -/
theorem sigmaSumSeq_twistedGabidulinCode_zero [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : k + 1 ≤ Module.finrank K L)
    (η : L) :
    sigmaSumSeq σ (twistedGabidulinCode K L σ k η) 0 = k := by
  rw [sigmaSumSeq_zero, finrank_twistedGabidulinCode hσ hk η]

/-- For $2 \le k$, $\eta \ne 0$, and $1 \le i \le [L : K] - k - 1$, the twisted Gabidulin code
satisfies `sigmaSumSeq σ (twistedGabidulinCode K L σ k η) i = k + i + 1`. -/
theorem sigmaSumSeq_twistedGabidulinCode_pos [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk : 2 ≤ k)
    {η : L} (hη : η ≠ 0) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Module.finrank K L - k - 1) :
    sigmaSumSeq σ (twistedGabidulinCode K L σ k η) i = k + i + 1 := by
  rw [sigmaSumSeq_def, sigmaSum_twistedGabidulinCode_pos hσ hk hη hi1,
    finrank_gabidulinCode hσ (by omega)]

/-- Combined Frobenius-shift dimension invariants `sigmaSumSeq` for twisted Gabidulin codes
$\mathcal{H}_{k, \sigma}(\eta, 0)$ ($2 \le k$, $\eta \ne 0$, $k + 1 \le [L : K]$). -/
theorem sigmaSumSeq_twistedGabidulinCode [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k + 1 ≤ Module.finrank K L) {η : L} (hη : η ≠ 0) :
    sigmaSumSeq σ (twistedGabidulinCode K L σ k η) 0 = k ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ Module.finrank K L - k - 1 →
        sigmaSumSeq σ (twistedGabidulinCode K L σ k η) i = k + i + 1 :=
  ⟨sigmaSumSeq_twistedGabidulinCode_zero hσ hkn η,
    fun _ hi1 hi2 ↦ sigmaSumSeq_twistedGabidulinCode_pos hσ hk2 hη hi1 hi2⟩

/-- Over finite fields $K \subseteq L$ of degree $n \ge 4$, for $2 \le k \le n - 2$ and
$\eta \ne 0$, the twisted Gabidulin code $\mathcal{H}_{k, \sigma}(\eta, 0)$ is not
code-equivalent to the Gabidulin code $\mathcal{G}_{k, \sigma}$. -/
theorem not_areEquivalentCodes_twistedGabidulin_gabidulin [Finite L]
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k + 2 ≤ Module.finrank K L) {η : L} (hη : η ≠ 0) :
    ¬ AreEquivalentCodes K L
        (twistedGabidulinCode K L σ k η : Set _)
        (gabidulinCode K L σ k : Set _) := by
  intro heq
  have h1 := sigmaSumSeq_eq_of_areEquivalentCodes σ heq 1
  rw [sigmaSumSeq_twistedGabidulinCode_pos hσ hk2 hη le_rfl (by omega),
    sigmaSumSeq_gabidulinCode hσ (by omega) (by omega) (by omega)] at h1
  omega

end TwistedGabidulinAPI

end GabidulinAndTwisted

/-! ### 3. Concrete Witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section ConcreteWitnesses

open Polynomial

private noncomputable abbrev gf4PolyEq : (ZMod 2)[X] := X ^ 2 + X + 1

private instance instFiniteSplittingFieldGF4 :
    Finite (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  Module.finite_of_finite (ZMod 2)

private instance instIsGaloisSplittingFieldGF4 :
    IsGalois (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  inferInstance

private lemma gf4PolyEq_natDegree : gf4PolyEq.natDegree = 2 := by
  dsimp [gf4PolyEq]; rw [add_assoc]; compute_degree!

private lemma gf4PolyEq_monic : gf4PolyEq.Monic := by
  dsimp [gf4PolyEq]; rw [add_assoc]; monicity!

private lemma irreducible_gf4PolyEq : Irreducible gf4PolyEq := by
  have hdeg := gf4PolyEq_natDegree
  rw [gf4PolyEq_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [mem_roots gf4PolyEq_monic.ne_zero, IsRoot.def] at ha
  have h0 : Polynomial.eval a (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := ha
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h0
  fin_cases a <;> revert h0 <;> decide

private lemma gf4Eq_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F] : (1 : F) + 1 = 0 := by
  rw [← map_one (algebraMap (ZMod 2) F), ← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]

private lemma gf4Eq_self_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) : x + x = 0 := by
  calc x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [gf4Eq_char_two, zero_mul]

private lemma exists_root_gf4PolyEq : ∃ α : SplittingField gf4PolyEq, α ^ 2 = α + 1 := by
  let F4 := SplittingField gf4PolyEq
  have hsplits : Splits (gf4PolyEq.map (algebraMap (ZMod 2) F4)) :=
    SplittingField.splits gf4PolyEq
  have hcard : (gf4PolyEq.map (algebraMap (ZMod 2) F4)).roots.card = 2 := by
    rw [← hsplits.natDegree_eq_card_roots, natDegree_map, gf4PolyEq_natDegree]
  have hpos : 0 < (gf4PolyEq.map (algebraMap (ZMod 2) F4)).roots.card := by omega
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
  rw [mem_roots (gf4PolyEq_monic.map _).ne_zero, IsRoot.def] at hα
  have h0 : α ^ 2 + α + 1 = 0 := by simpa using hα
  refine ⟨α, ?_⟩
  calc α ^ 2 = (α ^ 2 + α + 1) + (α + 1) - (α + α) - (1 + 1) := by ring
    _ = α + 1 := by rw [h0, gf4Eq_self_add α, gf4Eq_char_two]; ring

private lemma gf4Eq_finrank : Module.finrank (ZMod 2) (SplittingField gf4PolyEq) = 2 := by
  let K4 := AdjoinRoot gf4PolyEq
  have : Fact (Irreducible gf4PolyEq) := ⟨irreducible_gf4PolyEq⟩
  let β := AdjoinRoot.root gf4PolyEq
  have hβ0 : β ^ 2 + β + 1 = 0 := by simpa using AdjoinRoot.eval₂_root gf4PolyEq
  have hsplits : Splits (gf4PolyEq.map (algebraMap (ZMod 2) K4)) := by
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; simpa using hβ0) :
      (X - C β) ∣ gf4PolyEq.map (algebraMap (ZMod 2) K4))
    have hq_ne : q ≠ 0 := by
      rintro rfl; rw [mul_zero] at hq
      exact (gf4PolyEq_monic.map (algebraMap (ZMod 2) K4)).ne_zero hq
    have hq_deg : q.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [natDegree_map, gf4PolyEq_natDegree, natDegree_mul (X_sub_C_ne_zero β) hq_ne,
        natDegree_X_sub_C] at h1
      omega
    rw [hq]; exact Splits.mul (Splits.X_sub_C β) (Splits.of_natDegree_le_one (by omega))
  have hadj : Algebra.adjoin (ZMod 2) (gf4PolyEq.rootSet K4) = ⊤ := by
    rw [eq_top_iff]; intro x hx; clear hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ ?_ n)
      exact Algebra.subset_adjoin ((mem_rootSet_of_ne gf4PolyEq_monic.ne_zero).mpr
        (by simpa [aeval_def] using hβ0))
  have his : IsSplittingField (ZMod 2) K4 gf4PolyEq := ⟨hsplits, hadj⟩
  let e : K4 ≃ₐ[ZMod 2] SplittingField gf4PolyEq := IsSplittingField.algEquiv K4 gf4PolyEq
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis gf4PolyEq_monic.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim gf4PolyEq_monic.ne_zero, gf4PolyEq_natDegree]

private lemma gf4Eq_frob_root :
    ∃ α : SplittingField gf4PolyEq,
      frobeniusAlgEquiv (ZMod 2) (SplittingField gf4PolyEq) α = α + 1 := by
  obtain ⟨α, hα_sq⟩ := exists_root_gf4PolyEq
  exact ⟨α, by simp [frobeniusAlgEquiv_apply, hα_sq]⟩

private lemma gf4Eq_ne_add_one {F : Type*} [Field F] (x : F) : x + 1 ≠ x := fun h ↦
  one_ne_zero (by
    calc (1 : F) = (x + 1) - x := by ring
      _ = x - x := by rw [h]
      _ = 0 := sub_self x)

private lemma exists_not_areEquivalentCodes_of_finrank_two
    (F4 : Type*) [Field F4] [Finite F4] [Algebra (ZMod 2) F4]
    (hfin : Module.finrank (ZMod 2) F4 = 2)
    (α : F4) (hσα : frobeniusAlgEquiv (ZMod 2) F4 α = α + 1) :
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      Module.finrank F4 C₁ = 1 ∧ Module.finrank F4 C₂ = 1 ∧
      ¬ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  let C₁ := gabidulinCode (ZMod 2) F4 σ 1
  let T₀ : F4 →ₗ[ZMod 2] F4 := eval (σ := σ) (frobMonomial 1 1 + frobMonomial 0 1)
  have hT₀_α : T₀ α = 1 := by
    simp only [T₀, eval_add, LinearMap.add_apply, eval_frobMonomial hgen, zpow_one, zpow_zero,
      AlgEquiv.one_apply, one_mul]
    change σ α + α = 1
    rw [hσα, add_assoc, add_comm 1 α, ← add_assoc, gf4Eq_self_add α, zero_add]
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦
    one_ne_zero (show (1 : F4) = 0 by rw [← hT₀_α, h0, LinearMap.zero_apply])
  let C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {T₀}
  refine ⟨C₁, C₂, finrank_gabidulinCode hgen (by rw [hfin]; norm_num),
    finrank_span_singleton hT₀_ne, fun heq ↦ ?_⟩
  have hseq := sigmaSumSeq_eq_of_areEquivalentCodes σ heq 1
  have hs1 : sigmaSumSeq σ C₁ 1 = 2 :=
    sigmaSumSeq_gabidulinCode hgen le_rfl (by rw [hfin]; norm_num) (by rw [hfin])
  have hσT₀ : σ.toLinearMap ∘ₗ T₀ = T₀ := by
    have hpow2 : σ ^ 2 = 1 := by
      have h := pow_finrank_eq_one hgen
      rwa [hfin] at h
    ext x
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, T₀, eval_add,
      LinearMap.add_apply, eval_frobMonomial hgen, zpow_one, zpow_zero, AlgEquiv.one_apply,
      one_mul, map_add]
    have hσ2x : σ (σ x) = x := by
      simpa [pow_two, AlgEquiv.mul_apply] using DFunLike.congr_fun hpow2 x
    rw [hσ2x, add_comm]
  have hshift2 : galShift σ C₂ = C₂ := by
    rw [galShift_span, Set.image_singleton, hσT₀]
  have hsum2 : sigmaSum σ C₂ 1 = C₂ := by
    rw [sigmaSum_succ, sigmaSum_zero, hshift2, sup_idem]
  have hs2 : sigmaSumSeq σ C₂ 1 = 1 := by
    rw [sigmaSumSeq_def, hsum2, finrank_span_singleton hT₀_ne]
  omega

private lemma exists_galShift_areEquivalentCodes_of_finrank_two
    (F4 : Type*) [Field F4] [Finite F4] [Algebra (ZMod 2) F4]
    (α : F4) (hσα : frobeniusAlgEquiv (ZMod 2) F4 α = α + 1) :
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      C₁ ≠ C₂ ∧ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  let C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {(1 : F4 →ₗ[ZMod 2] F4)}
  let C₁ : Submodule F4 (F4 →ₗ[ZMod 2] F4) := galShift σ C₂
  refine ⟨C₁, C₂, ?_, ?_⟩
  · intro heq
    have hmem : σ.toLinearMap ∈ C₁ := ⟨(1 : F4 →ₗ[ZMod 2] F4),
      Submodule.subset_span (Set.mem_singleton _), rfl⟩
    rw [heq] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := DFunLike.congr_fun hc (1 : F4)
    change c * (1 : F4) = σ 1 at h1
    rw [mul_one, map_one] at h1
    have hα := DFunLike.congr_fun hc α
    change c * α = σ α at hα
    rw [h1, one_mul] at hα
    exact gf4Eq_ne_add_one α (hσα.symm.trans hα.symm)
  · let uσ : (F4 →ₗ[ZMod 2] F4)ˣ :=
      { val := σ.toLinearMap
        inv := σ.symm.toLinearMap
        val_inv := by ext x; simp
        inv_val := by ext x; simp }
    refine ⟨uσ, 1, 1, ?_⟩
    ext T
    simp only [Set.mem_image, SetLike.mem_coe, conjAut_one, Units.val_one, C₁, mem_galShift]
    refine ⟨fun ⟨f, hf, hT⟩ ↦ ⟨f, hf, ?_⟩, fun ⟨f, hf, hT⟩ ↦ ⟨f, hf, ?_⟩⟩
    · subst hT; ext x; simp [uσ]
    · subst hT; ext x; simp [uσ]

private lemma exists_sigmaSumSeq_gabidulinCode_of_finrank_two
    (F4 : Type*) [Field F4] [Finite F4] [Algebra (ZMod 2) F4]
    (hfin : Module.finrank (ZMod 2) F4 = 2) :
    ∃ (σ : F4 ≃ₐ[ZMod 2] F4),
      sigmaSumSeq σ (gabidulinCode (ZMod 2) F4 σ 1) 0 = 1 ∧
      sigmaSumSeq σ (gabidulinCode (ZMod 2) F4 σ 1) 1 = 2 := by
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  refine ⟨σ, ?_, ?_⟩
  · exact sigmaSumSeq_gabidulinCode hgen le_rfl (by rw [hfin]; norm_num) (by omega)
  · exact sigmaSumSeq_gabidulinCode hgen le_rfl (by rw [hfin]; norm_num) (by rw [hfin])

/-- Positive code-equivalence witness over $\mathbb{F}_4 / \mathbb{F}_2$ via `galShift`: the two
distinct $1$-dimensional $\mathbb{F}_4$-subspaces $\mathrm{span}_{\mathbb{F}_4}\{\mathrm{id}\}$
and $\sigma(\mathrm{span}_{\mathbb{F}_4}\{\mathrm{id}\})$ are code-equivalent. -/
theorem exists_galShift_areEquivalentCodes_gf4 :
    let F4 := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      C₁ ≠ C₂ ∧ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  obtain ⟨α, hσα⟩ := gf4Eq_frob_root
  exact exists_galShift_areEquivalentCodes_of_finrank_two (SplittingField gf4PolyEq) α hσα

/-- Negative code-equivalence witness over $\mathbb{F}_4 / \mathbb{F}_2$ via `sigmaSumSeq`: the
$1$-dimensional Gabidulin code $\mathcal{G}_{1, \sigma}$ (with $s_1^\sigma = 2$) and the
$1$-dimensional trace-map code $\mathrm{span}_{\mathbb{F}_4}\{x + x^\sigma\}$ (with
$s_1^\sigma = 1$) are not code-equivalent. -/
theorem exists_sigmaSumSeq_not_areEquivalentCodes_gf4 :
    let F4 := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])
    ∃ C₁ C₂ : Submodule F4 (F4 →ₗ[ZMod 2] F4),
      Module.finrank F4 C₁ = 1 ∧ Module.finrank F4 C₂ = 1 ∧
      ¬ AreEquivalentCodes (ZMod 2) F4 (C₁ : Set _) (C₂ : Set _) := by
  obtain ⟨α, hσα⟩ := gf4Eq_frob_root
  exact exists_not_areEquivalentCodes_of_finrank_two
    (SplittingField gf4PolyEq) gf4Eq_finrank α hσα

/-- Concrete `sigmaSumSeq` witness on `gabidulinCode` over $\mathbb{F}_4 / \mathbb{F}_2$:
for $k = 1$, $s_0^\sigma(\mathcal{G}_{1, \sigma}) = 1$ and
$s_1^\sigma(\mathcal{G}_{1, \sigma}) = 2$. -/
theorem exists_sigmaSumSeq_gabidulinCode_gf4 :
    let F4 := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])
    ∃ (σ : F4 ≃ₐ[ZMod 2] F4),
      sigmaSumSeq σ (gabidulinCode (ZMod 2) F4 σ 1) 0 = 1 ∧
      sigmaSumSeq σ (gabidulinCode (ZMod 2) F4 σ 1) 1 = 2 :=
  exists_sigmaSumSeq_gabidulinCode_of_finrank_two (SplittingField gf4PolyEq) gf4Eq_finrank

end ConcreteWitnesses

end LinearizedRankMetric
