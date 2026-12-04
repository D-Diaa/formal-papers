module

public import PaperLib.Dynamics.Ergodic.TopologicalModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# Exact-Period Strictly Uniform Models

This module constructs a compact metric Borel strictly uniform homeomorphic model on
`Set.Icc (-1 : ℝ) 1 × Fin p` for any invertible measure-preserving transformation of exact period
`p ≥ 1` on a standard Borel probability space. Together with the metric one-point compactification
gluing theorem, this reduces Hansel's strictly uniform model theorem (Hansel 1974, Theorem 1) to
the purely aperiodic case.

## References

* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPeriodicModel

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

private lemma measurable_iterate_eqv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

private noncomputable def squeezeReal (t : ℝ) : Set.Icc (-1 : ℝ) 1 :=
  ⟨t / (1 + |t|), by
    have hden : 0 < 1 + |t| := by positivity
    have hlt : |t| < 1 + |t| := by linarith
    have habs : |t / (1 + |t|)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden]
      exact hlt.le
    exact abs_le.mp habs⟩

private lemma measurable_squeezeReal : Measurable squeezeReal := by
  have hcont : Continuous (fun t : ℝ => t / (1 + |t|)) :=
    continuous_id.div (continuous_const.add continuous_abs) (fun t => by positivity)
  exact (hcont.subtype_mk _).measurable

private lemma injective_squeezeReal : Function.Injective squeezeReal := by
  intro a b hab
  have h : a / (1 + |a|) = b / (1 + |b|) := congrArg Subtype.val hab
  have hda : 0 < 1 + |a| := by positivity
  have hdb : 0 < 1 + |b| := by positivity
  have hmul : a * (1 + |b|) = b * (1 + |a|) := (div_eq_div_iff hda.ne' hdb.ne').mp h
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at hmul; linarith
  · push Not at hb
    have h1 : 0 ≤ a * (1 + |b|) := mul_nonneg ha hdb.le
    have h2 : b * (1 + |a|) < 0 := mul_neg_of_neg_of_pos hb hda
    linarith
  · push Not at ha
    have h1 : a * (1 + |b|) < 0 := mul_neg_of_neg_of_pos ha hdb
    have h2 : 0 ≤ b * (1 + |a|) := mul_nonneg hb hda.le
    linarith
  · push Not at ha hb
    rw [abs_of_neg ha, abs_of_neg hb] at hmul; linarith

private def finSuccMod (p : ℕ) (hp : 1 ≤ p) : Fin p ≃ₜ Fin p where
  toFun r := ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩
  invFun r := ⟨(r.1 + (p - 1)) % p, Nat.mod_lt _ hp⟩
  left_inv r := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have h : r.1 + 1 + (p - 1) = r.1 + p := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  right_inv r := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have h : r.1 + (p - 1) + 1 = r.1 + p := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Every invertible measure-preserving transformation `e` of exact period `p ≥ 1` on a standard
Borel probability space `(X, μ)` admits a compact metric Borel strictly uniform homeomorphic model
on `Set.Icc (-1 : ℝ) 1 × Fin p`. -/
theorem exists_strictlyUniformModel_of_exactPeriod {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ x : X, e^[p] x = x ∧ ∀ k : ℕ, 1 ≤ k → k < p → e^[k] x ≠ x) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) := by
  classical
  let Y : Type := Set.Icc (-1 : ℝ) 1 × Fin p
  let S : Y ≃ₜ Y := (Homeomorph.refl (Set.Icc (-1 : ℝ) 1)).prodCongr (finSuccMod p hp)
  have hS_iter : ∀ k : ℕ, ∀ y : Y,
      (S : Y → Y)^[k] y = (y.1, ⟨(y.2.1 + k) % p, Nat.mod_lt _ hp⟩) := fun k y => by
    induction k with
    | zero => exact Prod.ext rfl (Fin.ext (by simp [Nat.mod_eq_of_lt y.2.2]))
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext rfl (Fin.ext ?_)
      change (((y.2.1 + k) % p) + 1) % p = (y.2.1 + (k + 1)) % p
      rw [Nat.mod_add_mod, add_assoc]
  -- Strictly uniform on (Y, S)
  have hS_unif : IsUniform (S : Y → Y) := by
    intro f
    let g : Y → ℝ := fun y => (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, f ((S : Y → Y)^[k] y)
    refine ⟨g, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
    have hcomp : IsCompact (Set.univ : Set Y) := isCompact_univ
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn f.continuous.continuousOn
    let M : ℝ := max (|C|) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hf_bnd : ∀ y : Y, |f y| ≤ M := fun y =>
      le_trans (by simpa [Real.norm_eq_abs] using hC y (mem_univ y))
        (le_trans (le_abs_self C) (le_max_left _ _))
    obtain ⟨W₀, hW₀⟩ := exists_nat_gt (2 * (p : ℝ) * M / ε)
    refine eventually_atTop.mpr ⟨max 1 W₀, fun W hW y => ?_⟩
    have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by have := le_max_left 1 W₀; omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    let q : ℕ := W / p
    let s : ℕ := W % p
    have hW_eq : W = q * p + s := (Nat.div_add_mod W p).symm.trans (by ring)
    have hs_lt : s < p := Nat.mod_lt W hp
    let Psum : ℝ := ∑ k ∈ Finset.range p, f ((S : Y → Y)^[k] y)
    have hS_mod : ∀ m : ℕ, (S : Y → Y)^[m] y = (S : Y → Y)^[m % p] y := fun m => by
      rw [hS_iter, hS_iter]
      refine Prod.ext rfl (Fin.ext ?_)
      simp only [Nat.add_mod_mod]
    have hbsum : birkhoffSum (S : Y → Y) f W y =
        (q : ℝ) * Psum + ∑ r ∈ Finset.range s, f ((S : Y → Y)^[r] y) := by
      have hdecomp : ∀ a : ℕ, birkhoffSum (S : Y → Y) f (a * p + s) y =
          (a : ℝ) * Psum + ∑ r ∈ Finset.range s, f ((S : Y → Y)^[r] y) := fun a => by
        induction a with
        | zero =>
          simp only [zero_mul, zero_add, Nat.cast_zero, birkhoffSum]
        | succ a ih =>
          have heq : (a + 1) * p + s = (a * p + s) + p := by ring
          rw [heq]
          simp only [birkhoffSum] at ih ⊢
          rw [Finset.sum_range_add, ih]
          have hblock : ∑ k ∈ Finset.range p, f ((S : Y → Y)^[a * p + s + k] y) = Psum := by
            have hshift : ∀ r : ℕ, ∑ k ∈ Finset.range p, f ((S : Y → Y)^[(r + k) % p] y) =
                Psum := fun r => by
              refine Finset.sum_bij (fun k _ => (r + k) % p)
                (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))
                (fun k₁ hk₁ k₂ hk₂ hmod => ?_)
                (fun j hj => ?_)
                (fun k _ => rfl)
              · rw [Finset.mem_range] at hk₁ hk₂
                have h1 : (r + k₁) % p = (r + k₂) % p := hmod
                have h2 : k₁ % p = k₂ % p := by
                  have := congrArg (fun t => (t + (p - r % p)) % p) h1
                  rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
                  have hr : r % p < p := Nat.mod_lt r hp
                  have hrew : ∀ k, r + k + (p - r % p) = p * (r / p + 1) + k := fun k => by
                    have hdiv := Nat.div_add_mod r p
                    have hmul : p * (r / p + 1) = p * (r / p) + p := by ring
                    omega
                  rw [hrew k₁, hrew k₂] at this
                  simpa [Nat.mul_add_mod] using this
                rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at h2
              · rw [Finset.mem_range] at hj
                refine ⟨(j + p - r % p) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
                rw [Nat.add_mod_mod]
                have hr : r % p < p := Nat.mod_lt r hp
                have hdiv := Nat.div_add_mod r p
                have hmul : p * (r / p + 1) = p * (r / p) + p := by ring
                have hrew : r + (j + p - r % p) = p * (r / p + 1) + j := by omega
                rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            calc ∑ k ∈ Finset.range p, f ((S : Y → Y)^[a * p + s + k] y)
                = ∑ k ∈ Finset.range p, f ((S : Y → Y)^[(a * p + s + k) % p] y) :=
                  Finset.sum_congr rfl fun k _ => by rw [← hS_mod]
              _ = Psum := hshift (a * p + s)
          rw [hblock]
          push_cast; ring
      rw [hW_eq]
      exact hdecomp q
    have hPsum_bnd : |Psum| ≤ (p : ℝ) * M := by
      calc |Psum| ≤ ∑ k ∈ Finset.range p, |f ((S : Y → Y)^[k] y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range p, M := Finset.sum_le_sum fun k _ => hf_bnd _
        _ = (p : ℝ) * M := by simp
    have hrem_bnd : |∑ r ∈ Finset.range s, f ((S : Y → Y)^[r] y)| ≤ (p : ℝ) * M := by
      calc |∑ r ∈ Finset.range s, f ((S : Y → Y)^[r] y)|
          ≤ ∑ r ∈ Finset.range s, |f ((S : Y → Y)^[r] y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range s, M := Finset.sum_le_sum fun r _ => hf_bnd _
        _ = (s : ℝ) * M := by simp
        _ ≤ (p : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hs_lt.le) hM_pos.le
    let Rsum : ℝ := ∑ r ∈ Finset.range s, f ((S : Y → Y)^[r] y)
    have hdiff : birkhoffAverage ℝ (S : Y → Y) f W y - g y =
        (Rsum - (s : ℝ) * ((p : ℝ)⁻¹ * Psum)) / (W : ℝ) := by
      simp only [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, hbsum, g, Rsum]
      have hW_real : (W : ℝ) = (q : ℝ) * (p : ℝ) + (s : ℝ) := by exact_mod_cast hW_eq
      field_simp [hW_pos.ne', hp_pos.ne']
      rw [hW_real]; ring
    rw [Real.dist_eq, abs_sub_comm, hdiff, abs_div, abs_of_pos hW_pos]
    have hnum_bnd : |Rsum - (s : ℝ) * ((p : ℝ)⁻¹ * Psum)| ≤ 2 * (p : ℝ) * M := by
      have hs_le : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs_lt.le
      have h2 : |(s : ℝ) * ((p : ℝ)⁻¹ * Psum)| ≤ (p : ℝ) * M := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s), abs_of_pos (inv_pos.mpr hp_pos)]
        calc (s : ℝ) * ((p : ℝ)⁻¹ * |Psum|)
            ≤ (p : ℝ) * ((p : ℝ)⁻¹ * ((p : ℝ) * M)) := by gcongr
          _ = (p : ℝ) * M := by field_simp [hp_pos.ne']
      calc |Rsum - (s : ℝ) * ((p : ℝ)⁻¹ * Psum)|
          ≤ |Rsum| + |(s : ℝ) * ((p : ℝ)⁻¹ * Psum)| := abs_sub _ _
        _ ≤ (p : ℝ) * M + (p : ℝ) * M := add_le_add hrem_bnd h2
        _ = 2 * (p : ℝ) * M := by ring
    have hWgt : 2 * (p : ℝ) * M / ε < (W : ℝ) :=
      lt_of_lt_of_le hW₀ (Nat.cast_le.mpr (le_trans (le_max_right 1 W₀) hW))
    rw [div_lt_iff₀ hW_pos]
    rw [div_lt_iff₀ hε] at hWgt
    linarith
  have hS_semi : Dynamics.IsSemiSimple (S : Y → Y) := by
    intro y
    let M : Set Y := (fun k : Fin p => (S : Y → Y)^[k.1] y) '' Set.univ
    have hyM : y ∈ M := ⟨⟨0, hp⟩, mem_univ _, rfl⟩
    have hM_fin : M.Finite := Set.finite_univ.image _
    have hM_fwd : MapsTo (S : Y → Y) M M := by
      rintro _ ⟨k, _, rfl⟩
      refine ⟨⟨(k.1 + 1) % p, Nat.mod_lt _ hp⟩, mem_univ _, ?_⟩
      dsimp only
      rw [← Function.iterate_succ_apply' (S : Y → Y) k.1 y, hS_iter, hS_iter]
      exact Prod.ext rfl (Fin.ext (by simp [Nat.add_mod_mod]))
    refine ⟨M, ?_, hyM⟩
    rw [Dynamics.isMinimalSubset_iff]
    refine ⟨⟨y, hyM⟩, hM_fin.isClosed, hM_fwd, fun L hL hLne _ hLfwd => ?_⟩
    rcases hLne with ⟨z, hzL⟩
    rcases hL hzL with ⟨k₀, _, rfl⟩
    refine Subset.antisymm hL ?_
    rintro _ ⟨k, _, rfl⟩
    have hreach : ∀ r : ℕ, (S : Y → Y)^[r] ((S : Y → Y)^[k₀.1] y) ∈ L := fun r => by
      induction r with
      | zero => exact hzL
      | succ r ih => rw [Function.iterate_succ_apply']; exact hLfwd ih
    have hstep := hreach (p - k₀.1 + k.1)
    rw [← Function.iterate_add_apply] at hstep
    have heq : (S : Y → Y)^[p - k₀.1 + k.1 + k₀.1] y = (S : Y → Y)^[k.1] y := by
      rw [hS_iter, hS_iter]
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp only
      have hidx : p - k₀.1 + k.1 + k₀.1 = p + k.1 := by omega
      rw [hidx, ← add_assoc, add_comm y.2.1 p, add_assoc, Nat.add_mod_left]
    rwa [heq] at hstep
  -- Construct measurable injective intertwining map Φ : X → Y
  let emb : X → ℝ := embeddingReal X
  have hemb_meas : Measurable emb := measurable_embeddingReal X
  have hemb_inj : Function.Injective emb := (measurableEmbedding_embeddingReal X).injective
  have he_mod : ∀ x : X, ∀ m : ℕ, e^[m] x = e^[m % p] x := fun x m => by
    have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    congr 1
    induction (m / p) with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, (hper x).1, ih]
  -- Unique orbit minimizer k0(x) : Fin p minimizing emb (e^[k] x)
  have hex_min : ∀ x : X, ∃ k : Fin p, ∀ j : Fin p, emb (e^[k.1] x) ≤ emb (e^[j.1] x) := by
    intro x
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_min_image Finset.univ (fun j : Fin p => emb (e^[j.1] x)) hne
    exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩
  have huniq_min : ∀ x : X, ∀ k₁ k₂ : Fin p,
      (∀ j : Fin p, emb (e^[k₁.1] x) ≤ emb (e^[j.1] x)) →
      (∀ j : Fin p, emb (e^[k₂.1] x) ≤ emb (e^[j.1] x)) → k₁ = k₂ := by
    intro x k₁ k₂ h1 h2
    have heq : e^[k₁.1] x = e^[k₂.1] x := hemb_inj (le_antisymm (h1 k₂) (h2 k₁))
    by_contra hne
    have hval : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hdiff : e^[k₂.1 - k₁.1] (e^[k₁.1] x) = e^[k₁.1] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact heq.symm
      exact (hper (e^[k₁.1] x)).2 (k₂.1 - k₁.1) (by omega) (by omega) hdiff
    · have hdiff : e^[k₁.1 - k₂.1] (e^[k₂.1] x) = e^[k₂.1] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]; exact heq
      exact (hper (e^[k₂.1] x)).2 (k₁.1 - k₂.1) (by omega) (by omega) hdiff
  let k0 : X → Fin p := fun x => (hex_min x).choose
  have hk0_min : ∀ x : X, ∀ j : Fin p, emb (e^[(k0 x).1] x) ≤ emb (e^[j.1] x) := fun x =>
    (hex_min x).choose_spec
  have hk0_eq_iff : ∀ (x : X) (k : Fin p),
      k0 x = k ↔ ∀ j : Fin p, emb (e^[k.1] x) ≤ emb (e^[j.1] x) := fun x k =>
    ⟨fun h => h ▸ hk0_min x, fun h => huniq_min x (k0 x) k (hk0_min x) h⟩
  have hk0_meas : Measurable k0 := by
    refine measurable_to_countable' fun k => ?_
    have hpre : k0 ⁻¹' {k} = ⋂ j : Fin p, {x : X | emb (e^[k.1] x) ≤ emb (e^[j.1] x)} := by
      ext x; simp [hk0_eq_iff]
    rw [hpre]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (hemb_meas.comp (measurable_iterate_eqv e k.1))
      (hemb_meas.comp (measurable_iterate_eqv e j.1))
  let baseOf : X → X := fun x => e^[(k0 x).1] x
  let phaseOf : X → Fin p := fun x => ⟨(p - (k0 x).1) % p, Nat.mod_lt _ hp⟩
  have hbaseOf_meas : Measurable baseOf := by
    intro s hs
    have hpre : baseOf ⁻¹' s = ⋃ k : Fin p, k0 ⁻¹' {k} ∩ (e^[k.1] ⁻¹' s) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, baseOf]
      exact ⟨fun h => ⟨k0 x, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k =>
      (hk0_meas (measurableSet_singleton k)).inter (measurable_iterate_eqv e k.1 hs)
  have hphaseOf_meas : Measurable phaseOf :=
    show Measurable ((fun k : Fin p => (⟨(p - k.1) % p, Nat.mod_lt _ hp⟩ : Fin p)) ∘ k0) from
      measurable_from_top.comp hk0_meas
  let Φ : X → Y := fun x => (squeezeReal (emb (baseOf x)), phaseOf x)
  have hΦ_meas : Measurable Φ :=
    (measurable_squeezeReal.comp (hemb_meas.comp hbaseOf_meas)).prodMk hphaseOf_meas
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ h
    have hb : baseOf x₁ = baseOf x₂ :=
      hemb_inj (injective_squeezeReal (congrArg Prod.fst h))
    have hph : phaseOf x₁ = phaseOf x₂ := congrArg Prod.snd h
    have hk_eq : k0 x₁ = k0 x₂ := by
      have h1 : (p - (k0 x₁).1) % p = (p - (k0 x₂).1) % p := congrArg Fin.val hph
      have h2 : (k0 x₁).1 < p := (k0 x₁).2
      have h3 : (k0 x₂).1 < p := (k0 x₂).2
      by_cases hz1 : (k0 x₁).1 = 0 <;> by_cases hz2 : (k0 x₂).1 = 0
      · exact Fin.ext (by omega)
      · rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact Fin.ext (by omega)
    have hit : e^[(k0 x₁).1] x₁ = e^[(k0 x₁).1] x₂ := by
      calc e^[(k0 x₁).1] x₁ = baseOf x₁ := rfl
        _ = baseOf x₂ := hb
        _ = e^[(k0 x₂).1] x₂ := rfl
        _ = e^[(k0 x₁).1] x₂ := by rw [hk_eq]
    exact (e.injective.iterate (k0 x₁).1) hit
  have hk0_step : ∀ x : X,
      k0 (e x) = ⟨((k0 x).1 + (p - 1)) % p, Nat.mod_lt _ hp⟩ := fun x => by
    rw [hk0_eq_iff]
    intro j
    have h1 : e^[((k0 x).1 + (p - 1)) % p] (e x) = e^[(k0 x).1] x := by
      rw [← Function.iterate_succ_apply, he_mod x]
      have hsum : (((k0 x).1 + (p - 1)) % p + 1) % p = (k0 x).1 := by
        rw [Nat.mod_add_mod]
        have : (k0 x).1 + (p - 1) + 1 = (k0 x).1 + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (k0 x).2]
      rw [hsum]
    have h2 : e^[j.1] (e x) = e^[(j.1 + 1) % p] x := by
      rw [← Function.iterate_succ_apply, he_mod x]
    rw [h1, h2]
    exact hk0_min x ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩
  have hΦ_equiv : ∀ x : X, Φ (e x) = S (Φ x) := fun x => by
    refine Prod.ext ?_ ?_
    · change squeezeReal (emb (baseOf (e x))) = squeezeReal (emb (baseOf x))
      congr 2
      change e^[(k0 (e x)).1] (e x) = e^[(k0 x).1] x
      rw [hk0_step x, ← Function.iterate_succ_apply, he_mod x]
      have hsum : (((k0 x).1 + (p - 1)) % p + 1) % p = (k0 x).1 := by
        rw [Nat.mod_add_mod]
        have : (k0 x).1 + (p - 1) + 1 = (k0 x).1 + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (k0 x).2]
      rw [hsum]
    · apply Fin.ext
      change (p - (k0 (e x)).1) % p = ((p - (k0 x).1) % p + 1) % p
      rw [hk0_step x]
      dsimp only
      have hk : (k0 x).1 < p := (k0 x).2
      by_cases hz : (k0 x).1 = 0
      · have hpm1 : p - 1 < p := by omega
        rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hpm1, Nat.sub_zero, Nat.mod_self, zero_add]
        have hsub : p - (p - 1) = 1 := by omega
        rw [hsub]
      · have h1 : ((k0 x).1 + (p - 1)) % p = (k0 x).1 - 1 := by
          have : (k0 x).1 + (p - 1) = ((k0 x).1 - 1) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : p - ((k0 x).1 - 1) = (p - (k0 x).1) + 1 := by omega
        have hlt : p - (k0 x).1 < p := by omega
        rw [h1, h2, Nat.mod_eq_of_lt hlt]
  -- Pushforward measure ν = μ.map Φ and full-measure isomorphism
  let ν : Measure Y := μ.map Φ
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hS_mp : MeasurePreserving (S : Y → Y) ν ν :=
    ⟨S.continuous.measurable, by
      rw [Measure.map_map S.continuous.measurable hΦ_meas]
      have hcomp : (S : Y → Y) ∘ Φ = Φ ∘ e := funext fun x => (hΦ_equiv x).symm
      rw [hcomp, ← Measure.map_map hΦ_meas e.measurable, hmp.map_eq]⟩
  have hΦ_emb : MeasurableEmbedding Φ := hΦ_meas.measurableEmbedding hΦ_inj
  let Y₀ : Set Y := Set.range Φ
  have hY₀_meas : MeasurableSet Y₀ := hΦ_emb.measurableSet_range
  have hY₀_null : ν Y₀ᶜ = 0 := by
    rw [Measure.map_apply hΦ_meas hY₀_meas.compl,
      show Φ ⁻¹' Y₀ᶜ = ∅ by ext x; simp [Y₀], measure_empty]
  have hY₀_fwd : MapsTo (S : Y → Y) Y₀ Y₀ := by
    rintro _ ⟨x, rfl⟩; exact ⟨e x, hΦ_equiv x⟩
  let eXY : (Set.univ : Set X) ≃ᵐ Y₀ :=
    (MeasurableEquiv.Set.univ X).trans
      ((hΦ_meas.subtype_mk : Measurable (Set.rangeFactorization Φ)).measurableEquivOfBijective
        ⟨fun _ _ h => hΦ_inj (congrArg Subtype.val h),
          fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
  have heXY_mp : MeasurePreserving eXY (μ.comap Subtype.val) (ν.comap Subtype.val) :=
    ⟨eXY.measurable, by
      have hembY : MeasurableEmbedding (Subtype.val : Y₀ → Y) :=
        MeasurableEmbedding.subtype_coe hY₀_meas
      rw [← hembY.comap_map ((μ.comap Subtype.val).map eXY),
        Measure.map_map hembY.measurable eXY.measurable]
      have hcomp : (Subtype.val : Y₀ → Y) ∘ eXY =
          Φ ∘ (Subtype.val : ↥(Set.univ : Set X) → X) := rfl
      rw [hcomp, ← Measure.map_map hΦ_meas measurable_subtype_coe,
        map_comap_subtype_coe MeasurableSet.univ, Measure.restrict_univ]⟩
  have hIso : IsFullMeasureIsomorphic (e : X → X) μ (S : Y → Y) ν :=
    ⟨Set.univ, Y₀, .univ, hY₀_meas, by simp, hY₀_null, mapsTo_univ _ _, hY₀_fwd, eXY,
      heXY_mp, fun x => Subtype.ext (hΦ_equiv x.1)⟩
  let mFin : MetricSpace (Fin p) :=
    let m0 : MetricSpace (Fin p) :=
      MetricSpace.induced (fun r : Fin p => (r.1 : ℝ))
        (fun _ _ h => Fin.ext (Nat.cast_injective h)) inferInstance
    m0.replaceTopology (by
      have h1 : (inferInstance : TopologicalSpace (Fin p)) = ⊥ := DiscreteTopology.eq_bot
      have h2 : m0.toUniformSpace.toTopologicalSpace = ⊥ := by
        refine le_antisymm (fun s _ => ?_) bot_le
        rw [@Metric.isOpen_iff _ m0.toPseudoMetricSpace]
        intro r hr
        refine ⟨1 / 2, by norm_num, fun q hq => ?_⟩
        have hq' : |(q.1 : ℝ) - (r.1 : ℝ)| < 1 / 2 := by
          change dist (q.1 : ℝ) (r.1 : ℝ) < 1 / 2 at hq
          rwa [Real.dist_eq] at hq
        have hqr : q = r := by
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hge : (q.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)] at hq'; linarith
          · have hge : (r.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)] at hq'; linarith
        rwa [hqr]
      exact h1.trans h2.symm)
  let _ : MetricSpace (Fin p) := mFin
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, S,
    ⟨ν, hS_mp, hν_prob, hIso⟩, hS_unif, hS_semi⟩

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPeriodicModel
