/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.ClassicalBootstrap

import PaperLib.Analysis.PDE.Chemotaxis.NeumannGreenPairing

/-!
# Maximal Continuation and `L^∞ × W^{1,q}` Blow-Up Alternative on Smooth Connected Domains

This module upgrades ball-uniform local classical solvability (`ClassicalBootstrap`) on smooth
bounded connected Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) to full maximal classical well-posedness and
the `L^∞(Ω) × W^{1,q}(Ω)` (`q > n`) blow-up alternative:

1. **Overlap continuation and maximal gluing (`0 ≤ α`)**: gluing classical solutions up to the
   supremum horizon `Tmax ∈ (0, ∞]` via `chemotaxis_classical_uniqueness_connected` yields
   finite-subhorizon chemical positivity (`chemotaxis_chemical_lower_bound`), `W^{1,q}(Ω)`
   regularity (`lq_grad_duhamel_scalar_forcing_bound`), and the blow-up alternative at finite
   `Tmax` via Morrey supremum control (`exists_morrey_sup_bound_of_w1q`).
2. **General linear damping `α ∈ ℝ`**: shifting `α' := max α 0` and
   `g'(u, v) := g(u, v) + (α' - α) v` reduces arbitrary `α : ℝ` to `0 ≤ α'`.

## Main results

* `PaperLib.Analysis.PDE.chemotaxis_wellposedness_connected_nonneg`: maximal classical
  well-posedness and `L^∞ × W^{1,q}` blow-up alternative on smooth connected domains for `0 ≤ α`.
* `PaperLib.Analysis.PDE.chemotaxis_wellposedness_connected`: maximal classical well-posedness and
  `L^∞ × W^{1,q}` blow-up alternative on smooth connected domains for arbitrary `α : ℝ`.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107, Theorem 3.1.
* H. Amann, *Nonhomogeneous linear and quasilinear elliptic and parabolic boundary value problems*,
  Function Spaces, Differential Operators and Nonlinear Analysis, Teubner-Texte zur Mathematik 133
  (1993), 9–126, Theorems 14.4 and 14.6.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

section MaximalContinuation

private lemma isChemotaxisClassicalSol_mono {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d₁ d₂ α : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T T' : ℝ}
    (h : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T) (hT' : 0 < T') (hle : T' ≤ T) :
    IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T' := by
  have hIco : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hle
  have hIoo : Ioo 0 T' ⊆ Ioo 0 T := Ioo_subset_Ioo_right hle
  rcases h with ⟨_, hu0, hv0, hunn, hvpos, huc, hvc, hc2, hgu, hgv, hlu, hlv, hdu, hdv, hbc⟩
  exact ⟨hT', hu0, hv0,
    fun x hx t ht ↦ hunn x hx t (hIco ht), fun x hx t ht ↦ hvpos x hx t (hIco ht),
    huc.mono (prod_mono Subset.rfl hIco), hvc.mono (prod_mono Subset.rfl hIco),
    fun t ht x hx ↦ hc2 t (hIoo ht) x hx,
    hgu.mono (prod_mono Subset.rfl hIoo), hgv.mono (prod_mono Subset.rfl hIoo),
    hlu.mono (prod_mono Subset.rfl hIoo), hlv.mono (prod_mono Subset.rfl hIoo),
    fun x hx t ht ↦ hdu x hx t (hIoo ht), fun x hx t ht ↦ hdv x hx t (hIoo ht),
    fun x hx t ht ↦ hbc x hx t (hIoo ht)⟩

private lemma isChemotaxisClassicalSol_of_forall_lt_aux {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d₁ d₂ α : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hall : ∀ T' ∈ Ioo 0 T, IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T') :
    IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T := by
  have hIco : ∀ {t : ℝ}, t ∈ Ico 0 T → (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Ico 0 ((t + T) / 2) :=
    fun ht ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨ht.1, by linarith [ht.2]⟩⟩
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo 0 T → (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Ioo 0 ((t + T) / 2) :=
    fun ht ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨ht.1, by linarith [ht.2]⟩⟩
  have hhalf : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hGlue : ∀ {β : Type} [TopologicalSpace β] {J : Set ℝ} {F : EuclideanSpace ℝ (Fin n) × ℝ → β},
      (∀ t ∈ J, 0 ≤ t ∧ t < T) →
      (∀ T' ∈ Ioo 0 T, ContinuousOn F (closure Ω ×ˢ (J ∩ Iio T'))) →
      ContinuousOn F (closure Ω ×ˢ J) := fun hJ hF p hp ↦ by
    obtain ⟨hp0, hpT⟩ := hJ p.2 hp.2
    let T' := (p.2 + T) / 2
    have hp_lt : p.2 < T' := by dsimp [T']; linarith
    exact (hF T' ⟨by dsimp [T']; linarith, by dsimp [T']; linarith⟩ p ⟨hp.1, hp.2, hp_lt⟩
      ).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨univ ×ˢ Iio T', isOpen_univ.prod isOpen_Iio,
        ⟨trivial, hp_lt⟩, fun _ hq ↦ ⟨hq.2.1, hq.2.2, hq.1.2⟩⟩)
  refine ⟨hT, (hall _ hhalf).2.1, (hall _ hhalf).2.2.1,
    fun x hx t ht ↦ (hall _ (hIco ht).1).2.2.2.1 x hx t (hIco ht).2,
    fun x hx t ht ↦ (hall _ (hIco ht).1).2.2.2.2.1 x hx t (hIco ht).2,
    hGlue (fun _ ht ↦ ht) fun T' h ↦ by
      rw [Ico_inter_Iio, min_eq_right h.2.le]; exact (hall T' h).2.2.2.2.2.1,
    hGlue (fun _ ht ↦ ht) fun T' h ↦ by
      rw [Ico_inter_Iio, min_eq_right h.2.le]; exact (hall T' h).2.2.2.2.2.2.1,
    fun t ht x hx ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.1 t (hIoo ht).2 x hx,
    hGlue (fun _ ht ↦ ⟨ht.1.le, ht.2⟩) fun T' h ↦ by
      rw [Ioo_inter_Iio, min_eq_right h.2.le]; exact (hall T' h).2.2.2.2.2.2.2.2.1,
    hGlue (fun _ ht ↦ ⟨ht.1.le, ht.2⟩) fun T' h ↦ by
      rw [Ioo_inter_Iio, min_eq_right h.2.le]; exact (hall T' h).2.2.2.2.2.2.2.2.2.1,
    hGlue (fun _ ht ↦ ⟨ht.1.le, ht.2⟩) fun T' h ↦ by
      rw [Ioo_inter_Iio, min_eq_right h.2.le]; exact (hall T' h).2.2.2.2.2.2.2.2.2.2.1,
    hGlue (fun _ ht ↦ ⟨ht.1.le, ht.2⟩) fun T' h ↦ by
      rw [Ioo_inter_Iio, min_eq_right h.2.le]; exact (hall T' h).2.2.2.2.2.2.2.2.2.2.2.1,
    fun x hx t ht ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t (hIoo ht).2,
    fun x hx t ht ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t (hIoo ht).2,
    fun x hx t ht ↦ (hall _ (hIoo ht).1).2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx t (hIoo ht).2⟩

private lemma chemotaxis_overlap_extend {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v u_ext v_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T t_s δ' : ℝ}
    (ht_s_pos : 0 < t_s) (ht_s_lt : t_s < T) (hT_lt : T < t_s + δ')
    (hvt_w1q : MemDomainW1p Ω (ENNReal.ofReal q) (fun x ↦ v x t_s))
    (hsol : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T)
    (hext : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g (fun x ↦ u x t_s) (fun x ↦ v x t_s)
      u_ext v_ext δ') :
    ∃ u_full v_full : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u_full v_full (t_s + δ') := by
  have hsub_pos : 0 < T - t_s := sub_pos.mpr ht_s_lt
  have hsub_le : T - t_s ≤ δ' := by linarith
  have hshift : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g (fun x ↦ u x t_s) (fun x ↦ v x t_s)
      (fun x s ↦ u x (t_s + s)) (fun x s ↦ v x (t_s + s)) (T - t_s) := by
    let trMap : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
      fun p ↦ (p.1, t_s + p.2)
    have hmap_co : MapsTo trMap (closure Ω ×ˢ Ico 0 (T - t_s)) (closure Ω ×ˢ Ico 0 T) :=
      fun p hp ↦ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hmap_oo : MapsTo trMap (closure Ω ×ˢ Ioo 0 (T - t_s)) (closure Ω ×ˢ Ioo 0 T) :=
      fun p hp ↦ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have htr_cont : Continuous trMap :=
      continuous_fst.prodMk (continuous_const.add continuous_snd)
    have htr_co : ContinuousOn trMap (closure Ω ×ˢ Ico 0 (T - t_s)) := htr_cont.continuousOn
    have htr_oo : ContinuousOn trMap (closure Ω ×ˢ Ioo 0 (T - t_s)) := htr_cont.continuousOn
    refine ⟨hsub_pos,
      fun _ _ ↦ by simp,
      fun _ _ ↦ by simp,
      fun x hx s hs ↦ hsol.2.2.2.1 x hx (t_s + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      fun x hx s hs ↦ hsol.2.2.2.2.1 x hx (t_s + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (hsol.2.2.2.2.2.1.comp htr_co hmap_co).congr fun _ _ ↦ rfl,
      (hsol.2.2.2.2.2.2.1.comp htr_co hmap_co).congr fun _ _ ↦ rfl,
      fun s hs x hx ↦ hsol.2.2.2.2.2.2.2.1 (t_s + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx,
      (hsol.2.2.2.2.2.2.2.2.1.comp htr_oo hmap_oo).congr fun _ _ ↦ rfl,
      (hsol.2.2.2.2.2.2.2.2.2.1.comp htr_oo hmap_oo).congr fun _ _ ↦ rfl,
      (hsol.2.2.2.2.2.2.2.2.2.2.1.comp htr_oo hmap_oo).congr fun _ _ ↦ rfl,
      (hsol.2.2.2.2.2.2.2.2.2.2.2.1.comp htr_oo hmap_oo).congr fun _ _ ↦ rfl,
      fun x hx s hs ↦ by
        have hd := hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (t_s + s)
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (hd.comp s ((hasDerivAt_id s).const_add t_s)).congr_deriv (mul_one _),
      fun x hx s hs ↦ by
        have hd := hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (t_s + s)
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (hd.comp s ((hasDerivAt_id s).const_add t_s)).congr_deriv (mul_one _),
      fun x hx s hs ν hν ↦ hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx (t_s + s)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ν hν⟩
  have hvt_cont : ContinuousOn (fun x ↦ v x t_s) (closure Ω) :=
    hsol.2.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, ht_s_pos.le, ht_s_lt⟩
  have hvt_pos : ∀ x ∈ closure Ω, 0 < v x t_s :=
    fun x hx ↦ hsol.2.2.2.2.1 x hx t_s ⟨ht_s_pos.le, ht_s_lt⟩
  have huniq := chemotaxis_classical_uniqueness_connected hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg
    hf_nn hg_nn hvt_cont hvt_pos hvt_w1q hshift
    (isChemotaxisClassicalSol_mono hext hsub_pos hsub_le)
  let u_f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if t ≤ t_s then u x t else u_ext x (t - t_s)
  let v_f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if t ≤ t_s then v x t else v_ext x (t - t_s)
  have heq_left : ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u_f x t = u x t ∧ v_f x t = v x t := by
    intro x hx t ht
    by_cases hle : t ≤ t_s
    · simp [u_f, v_f, hle]
    · push Not at hle
      simp only [u_f, v_f, not_le_of_gt hle, ↓reduceIte]
      have hu := huniq x hx (t - t_s) ⟨by linarith, by linarith [ht.2]⟩
      rw [add_sub_cancel] at hu
      exact ⟨hu.1.symm, hu.2.symm⟩
  have heq_right : ∀ x, ∀ t ∈ Ioo t_s (t_s + δ'),
      u_f x t = u_ext x (t - t_s) ∧ v_f x t = v_ext x (t - t_s) := fun x t ht ↦ by
    simp [u_f, v_f, not_le_of_gt ht.1]
  have hcd2_f : ∀ t ∈ Ioo 0 (t_s + δ'), ∀ x ∈ closure Ω,
      ContDiffAt ℝ 2 (fun y ↦ u_f y t) x ∧ ContDiffAt ℝ 2 (fun y ↦ v_f y t) x := by
    intro t ht x hx
    by_cases hle : t ≤ t_s
    · have hf1 : (fun y ↦ u_f y t) = fun y ↦ u y t := funext fun _ ↦ ite_eq_left hle
      have hf2 : (fun y ↦ v_f y t) = fun y ↦ v y t := funext fun _ ↦ ite_eq_left hle
      rw [hf1, hf2]
      exact hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, hle.trans_lt ht_s_lt⟩ x hx
    · push Not at hle
      have hf1 : (fun y ↦ u_f y t) = fun y ↦ u_ext y (t - t_s) :=
        funext fun _ ↦ ite_eq_right (not_le_of_gt hle)
      have hf2 : (fun y ↦ v_f y t) = fun y ↦ v_ext y (t - t_s) :=
        funext fun _ ↦ ite_eq_right (not_le_of_gt hle)
      rw [hf1, hf2]
      exact hext.2.2.2.2.2.2.2.1 (t - t_s) ⟨by linarith, by linarith [ht.2]⟩ x hx
  have hjet_left : ∀ p ∈ closure Ω ×ˢ Ioo 0 T,
      gradient (fun y ↦ u_f y p.2) p.1 = gradient (fun y ↦ u y p.2) p.1 ∧
      Δ (fun y ↦ u_f y p.2) p.1 = Δ (fun y ↦ u y p.2) p.1 ∧
      gradient (fun y ↦ v_f y p.2) p.1 = gradient (fun y ↦ v y p.2) p.1 ∧
      Δ (fun y ↦ v_f y p.2) p.1 = Δ (fun y ↦ v y p.2) p.1 := by
    intro p ⟨hx, ht⟩
    have ht_full : p.2 ∈ Ioo 0 (t_s + δ') := ⟨ht.1, ht.2.trans hT_lt⟩
    obtain ⟨hgU, hlU⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ.isOpen
      (fun y hy ↦ (heq_left y (subset_closure hy) p.2 (Ioo_subset_Ico_self ht)).1) hx
      (hcd2_f p.2 ht_full p.1 hx).1 (hsol.2.2.2.2.2.2.2.1 p.2 ht p.1 hx).1
    obtain ⟨hgV, hlV⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ.isOpen
      (fun y hy ↦ (heq_left y (subset_closure hy) p.2 (Ioo_subset_Ico_self ht)).2) hx
      (hcd2_f p.2 ht_full p.1 hx).2 (hsol.2.2.2.2.2.2.2.1 p.2 ht p.1 hx).2
    exact ⟨hgU, hlU, hgV, hlV⟩
  have hglue_co : ∀ {β : Type} [TopologicalSpace β] {F : EuclideanSpace ℝ (Fin n) × ℝ → β},
      ContinuousOn F (closure Ω ×ˢ Ico 0 T) →
      ContinuousOn F (closure Ω ×ˢ Ioo t_s (t_s + δ')) →
      ContinuousOn F (closure Ω ×ˢ Ico 0 (t_s + δ')) := fun h1 h2 p ⟨hx, ht⟩ ↦ by
    by_cases hlt : p.2 < T
    · exact (h1 p ⟨hx, ht.1, hlt⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨univ ×ˢ Iio T, isOpen_univ.prod isOpen_Iio, ⟨trivial, hlt⟩,
          fun _ hq ↦ ⟨hq.2.1, hq.2.2.1, hq.1.2⟩⟩)
    · have hgt : t_s < p.2 := lt_of_lt_of_le ht_s_lt (le_of_not_gt hlt)
      exact (h2 p ⟨hx, hgt, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨univ ×ˢ Ioi t_s, isOpen_univ.prod isOpen_Ioi, ⟨trivial, hgt⟩,
          fun _ hq ↦ ⟨hq.2.1, hq.1.2, hq.2.2.2⟩⟩)
  have hglue_oo : ∀ {β : Type} [TopologicalSpace β] {F : EuclideanSpace ℝ (Fin n) × ℝ → β},
      ContinuousOn F (closure Ω ×ˢ Ioo 0 T) →
      ContinuousOn F (closure Ω ×ˢ Ioo t_s (t_s + δ')) →
      ContinuousOn F (closure Ω ×ˢ Ioo 0 (t_s + δ')) := fun h1 h2 p ⟨hx, ht⟩ ↦ by
    by_cases hlt : p.2 < T
    · exact (h1 p ⟨hx, ht.1, hlt⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨univ ×ˢ Iio T, isOpen_univ.prod isOpen_Iio, ⟨trivial, hlt⟩,
          fun _ hq ↦ ⟨hq.2.1, hq.2.2.1, hq.1.2⟩⟩)
    · have hgt : t_s < p.2 := lt_of_lt_of_le ht_s_lt (le_of_not_gt hlt)
      exact (h2 p ⟨hx, hgt, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨univ ×ˢ Ioi t_s, isOpen_univ.prod isOpen_Ioi, ⟨trivial, hgt⟩,
          fun _ hq ↦ ⟨hq.2.1, hq.1.2, hq.2.2.2⟩⟩)
  have htr_sub : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, p.2 - t_s)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hmap_sub : MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, p.2 - t_s))
      (closure Ω ×ˢ Ioo t_s (t_s + δ')) (closure Ω ×ˢ Ioo 0 δ') :=
    fun p hp ↦ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine ⟨u_f, v_f, by linarith [hext.1],
    fun x hx ↦ (ite_eq_left ht_s_pos.le).trans (hsol.2.1 x hx),
    fun x hx ↦ (ite_eq_left ht_s_pos.le).trans (hsol.2.2.1 x hx),
    fun x hx t ht ↦ by
      by_cases hle : t ≤ t_s
      · rw [show u_f x t = u x t from ite_eq_left hle]
        exact hsol.2.2.2.1 x hx t ⟨ht.1, hle.trans_lt ht_s_lt⟩
      · push Not at hle
        rw [show u_f x t = u_ext x (t - t_s) from ite_eq_right (not_le_of_gt hle)]
        exact hext.2.2.2.1 x hx (t - t_s) ⟨by linarith, by linarith [ht.2]⟩,
    fun x hx t ht ↦ by
      by_cases hle : t ≤ t_s
      · rw [show v_f x t = v x t from ite_eq_left hle]
        exact hsol.2.2.2.2.1 x hx t ⟨ht.1, hle.trans_lt ht_s_lt⟩
      · push Not at hle
        rw [show v_f x t = v_ext x (t - t_s) from ite_eq_right (not_le_of_gt hle)]
        exact hext.2.2.2.2.1 x hx (t - t_s) ⟨by linarith, by linarith [ht.2]⟩,
    hglue_co (hsol.2.2.2.2.2.1.congr fun p hp ↦ (heq_left p.1 hp.1 p.2 hp.2).1)
      (((hext.2.2.2.2.2.1.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)).comp
        htr_sub.continuousOn hmap_sub).congr fun p hp ↦ (heq_right p.1 p.2 hp.2).1),
    hglue_co (hsol.2.2.2.2.2.2.1.congr fun p hp ↦ (heq_left p.1 hp.1 p.2 hp.2).2)
      (((hext.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)).comp
        htr_sub.continuousOn hmap_sub).congr fun p hp ↦ (heq_right p.1 p.2 hp.2).2),
    hcd2_f,
    hglue_oo (hsol.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_left p hp).1)
      ((hext.2.2.2.2.2.2.2.2.1.comp htr_sub.continuousOn hmap_sub).congr fun p hp ↦ by
        have hf : (fun x ↦ u_f x p.2) = fun x ↦ u_ext x (p.2 - t_s) :=
          funext fun x ↦ (heq_right x p.2 hp.2).1
        rw [hf]; rfl),
    hglue_oo (hsol.2.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_left p hp).2.2.1)
      ((hext.2.2.2.2.2.2.2.2.2.1.comp htr_sub.continuousOn hmap_sub).congr fun p hp ↦ by
        have hf : (fun x ↦ v_f x p.2) = fun x ↦ v_ext x (p.2 - t_s) :=
          funext fun x ↦ (heq_right x p.2 hp.2).2
        rw [hf]; rfl),
    hglue_oo (hsol.2.2.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_left p hp).2.1)
      ((hext.2.2.2.2.2.2.2.2.2.2.1.comp htr_sub.continuousOn hmap_sub).congr fun p hp ↦ by
        have hf : (fun x ↦ u_f x p.2) = fun x ↦ u_ext x (p.2 - t_s) :=
          funext fun x ↦ (heq_right x p.2 hp.2).1
        rw [hf]; rfl),
    hglue_oo (hsol.2.2.2.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_left p hp).2.2.2)
      ((hext.2.2.2.2.2.2.2.2.2.2.2.1.comp htr_sub.continuousOn hmap_sub).congr fun p hp ↦ by
        have hf : (fun x ↦ v_f x p.2) = fun x ↦ v_ext x (p.2 - t_s) :=
          funext fun x ↦ (heq_right x p.2 hp.2).2
        rw [hf]; rfl),
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ν hν ↦ ?_⟩
  · by_cases hlt : t < T
    · have ht_T : t ∈ Ioo 0 T := ⟨ht.1, hlt⟩
      have hev : u_f x =ᶠ[𝓝 t] u x := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with s hs
        exact (heq_left x (subset_closure hx) s (Ioo_subset_Ico_self hs)).1
      have hdiv : TauCeti.PDE.divVec (fun y ↦ (u y t * Φ (v y t)) •
          gradient (fun z ↦ v z t) y) x =
          TauCeti.PDE.divVec (fun y ↦ (u_f y t * Φ (v_f y t)) •
            gradient (fun z ↦ v_f z t) y) x := by
        have hfl : (fun y ↦ (u y t * Φ (v y t)) • gradient (fun z ↦ v z t) y) =ᶠ[𝓝 x]
            (fun y ↦ (u_f y t * Φ (v_f y t)) • gradient (fun z ↦ v_f z t) y) := by
          filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
          rw [(heq_left y (subset_closure hy) t (Ioo_subset_Ico_self ht_T)).1,
            (heq_left y (subset_closure hy) t (Ioo_subset_Ico_self ht_T)).2,
            (hjet_left (y, t) ⟨subset_closure hy, ht_T⟩).2.2.1]
        exact divVec_congr_nhds hfl
      refine ((hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ht_T).congr_of_eventuallyEq hev
        ).congr_deriv ?_
      rw [← (hjet_left (x, t) ⟨subset_closure hx, ht_T⟩).2.1, hdiv,
        (heq_left x (subset_closure hx) t (Ioo_subset_Ico_self ht_T)).1,
        (heq_left x (subset_closure hx) t (Ioo_subset_Ico_self ht_T)).2]
    · have hgt : t_s < t := lt_of_lt_of_le ht_s_lt (le_of_not_gt hlt)
      have hev : u_f x =ᶠ[𝓝 t] fun s ↦ u_ext x (s - t_s) := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with s hs
        exact (heq_right x s hs).1
      have hd := (hext.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (t - t_s)
        ⟨by linarith, by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).sub_const t_s)
      have hu_r : ∀ y, u_f y t = u_ext y (t - t_s) := fun y ↦ (heq_right y t ⟨hgt, ht.2⟩).1
      have hv_r : ∀ y, v_f y t = v_ext y (t - t_s) := fun y ↦ (heq_right y t ⟨hgt, ht.2⟩).2
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [mul_one, hu_r, hv_r]
  · by_cases hlt : t < T
    · have ht_T : t ∈ Ioo 0 T := ⟨ht.1, hlt⟩
      have hev : v_f x =ᶠ[𝓝 t] v x := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with s hs
        exact (heq_left x (subset_closure hx) s (Ioo_subset_Ico_self hs)).2
      refine ((hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ht_T).congr_of_eventuallyEq hev
        ).congr_deriv ?_
      rw [← (hjet_left (x, t) ⟨subset_closure hx, ht_T⟩).2.2.2,
        (heq_left x (subset_closure hx) t (Ioo_subset_Ico_self ht_T)).1,
        (heq_left x (subset_closure hx) t (Ioo_subset_Ico_self ht_T)).2]
    · have hgt : t_s < t := lt_of_lt_of_le ht_s_lt (le_of_not_gt hlt)
      have hev : v_f x =ᶠ[𝓝 t] fun s ↦ v_ext x (s - t_s) := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with s hs
        exact (heq_right x s hs).2
      have hd := (hext.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (t - t_s)
        ⟨by linarith, by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).sub_const t_s)
      have hu_r : ∀ y, u_f y t = u_ext y (t - t_s) := fun y ↦ (heq_right y t ⟨hgt, ht.2⟩).1
      have hv_r : ∀ y, v_f y t = v_ext y (t - t_s) := fun y ↦ (heq_right y t ⟨hgt, ht.2⟩).2
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [mul_one, hu_r, hv_r]
  · by_cases hlt : t < T
    · rw [(hjet_left (x, t) ⟨frontier_subset_closure hx, ht.1, hlt⟩).1,
        (hjet_left (x, t) ⟨frontier_subset_closure hx, ht.1, hlt⟩).2.2.1]
      exact hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx t ⟨ht.1, hlt⟩ ν hν
    · have hgt : t_s < t := lt_of_lt_of_le ht_s_lt (le_of_not_gt hlt)
      have hf1 : (fun y ↦ u_f y t) = fun y ↦ u_ext y (t - t_s) :=
        funext fun y ↦ (heq_right y t ⟨hgt, ht.2⟩).1
      have hf2 : (fun y ↦ v_f y t) = fun y ↦ v_ext y (t - t_s) :=
        funext fun y ↦ (heq_right y t ⟨hgt, ht.2⟩).2
      rw [hf1, hf2]
      exact hext.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx (t - t_s) ⟨by linarith, by linarith [ht.2]⟩ ν hν

private lemma chemotaxis_glue_maximal_lt {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀)
    {S_hor : Set ℝ} {Tmax : ℝ≥0∞}
    (hS_def : S_hor = {T : ℝ | 0 < T ∧ ∃ u v, IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T})
    (hex_gt : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal t < Tmax → ∃ T ∈ S_hor, t < T) :
    ∃ u_max v_max : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x, u_max x 0 = u₀ x ∧ v_max x 0 = v₀ x) ∧
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
        IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u_max v_max T := by
  classical
  have hmem_sol : ∀ {T : ℝ}, T ∈ S_hor →
      0 < T ∧ ∃ u v, IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T :=
    fun h ↦ by rwa [hS_def] at h
  let u_max : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if ht : 0 < t ∧ ENNReal.ofReal t < Tmax then
      (hmem_sol (hex_gt ht.1.le ht.2).choose_spec.1).2.choose x t
    else u₀ x
  let v_max : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if ht : 0 < t ∧ ENNReal.ofReal t < Tmax then
      (hmem_sol (hex_gt ht.1.le ht.2).choose_spec.1).2.choose_spec.choose x t
    else v₀ x
  have hn0 : ¬ ((0 : ℝ) < 0 ∧ ENNReal.ofReal 0 < Tmax) := fun h ↦ lt_irrefl 0 h.1
  refine ⟨u_max, v_max, fun x ↦ ⟨dite_eq_right hn0, dite_eq_right hn0⟩, fun T hT hlt_T ↦ ?_⟩
  obtain ⟨T₁, hT₁_S, hT_lt_T₁⟩ := hex_gt hT.le hlt_T
  obtain ⟨hT₁_pos, u₁, v₁, hsol₁⟩ := hmem_sol hT₁_S
  have heq_on : ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T,
      u_max x t = u₁ x t ∧ v_max x t = v₁ x t := by
    intro x hx t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · dsimp only [u_max, v_max]
      rw [dite_eq_right hn0, dite_eq_right hn0, hsol₁.2.1 x hx, hsol₁.2.2.1 x hx]
      exact ⟨rfl, rfl⟩
    · have hcond : 0 < t ∧ ENNReal.ofReal t < Tmax :=
        ⟨ht_pos, ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2).trans hlt_T⟩
      dsimp only [u_max, v_max]
      rw [dite_eq_left hcond, dite_eq_left hcond]
      let Tc := (hex_gt hcond.1.le hcond.2).choose
      have hTc_mem := hmem_sol (hex_gt hcond.1.le hcond.2).choose_spec.1
      have ht_lt_Tc : t < Tc := (hex_gt hcond.1.le hcond.2).choose_spec.2
      let uc := hTc_mem.2.choose
      let vc := hTc_mem.2.choose_spec.choose
      have hsol_c : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ uc vc Tc :=
        hTc_mem.2.choose_spec.choose_spec
      have hmin_pos : 0 < min Tc T₁ := lt_min hTc_mem.1 hT₁_pos
      exact chemotaxis_classical_uniqueness_connected hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg hf_nn hg_nn
        hv₀_cont hv₀_pos hv₀_w1q
        (isChemotaxisClassicalSol_mono hsol_c hmin_pos (min_le_left _ _))
        (isChemotaxisClassicalSol_mono hsol₁ hmin_pos (min_le_right _ _))
        x hx t ⟨ht_pos.le, lt_min ht_lt_Tc (ht.2.trans hT_lt_T₁)⟩
  have hcd2_max : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      ContDiffAt ℝ 2 (fun y ↦ u_max y t) x ∧ ContDiffAt ℝ 2 (fun y ↦ v_max y t) x := by
    intro t ht x hx
    have hcond : 0 < t ∧ ENNReal.ofReal t < Tmax :=
      ⟨ht.1, ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2).trans hlt_T⟩
    have hf1 : (fun y ↦ u_max y t) =
        fun y ↦ (hmem_sol (hex_gt hcond.1.le hcond.2).choose_spec.1).2.choose y t :=
      funext fun _ ↦ dite_eq_left hcond
    have hf2 : (fun y ↦ v_max y t) =
        fun y ↦ (hmem_sol (hex_gt hcond.1.le hcond.2).choose_spec.1).2.choose_spec.choose y t :=
      funext fun _ ↦ dite_eq_left hcond
    rw [hf1, hf2]
    exact (hmem_sol (hex_gt hcond.1.le hcond.2).choose_spec.1
      ).2.choose_spec.choose_spec.2.2.2.2.2.2.2.1 t
      ⟨ht.1, (hex_gt hcond.1.le hcond.2).choose_spec.2⟩ x hx
  have hjet_max : ∀ p ∈ closure Ω ×ˢ Ioo 0 T,
      gradient (fun y ↦ u_max y p.2) p.1 = gradient (fun y ↦ u₁ y p.2) p.1 ∧
      Δ (fun y ↦ u_max y p.2) p.1 = Δ (fun y ↦ u₁ y p.2) p.1 ∧
      gradient (fun y ↦ v_max y p.2) p.1 = gradient (fun y ↦ v₁ y p.2) p.1 ∧
      Δ (fun y ↦ v_max y p.2) p.1 = Δ (fun y ↦ v₁ y p.2) p.1 := by
    intro p ⟨hx, ht⟩
    have ht₁ : p.2 ∈ Ioo 0 T₁ := ⟨ht.1, ht.2.trans hT_lt_T₁⟩
    obtain ⟨hgU, hlU⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ.isOpen
      (fun y hy ↦ (heq_on y (subset_closure hy) p.2 (Ioo_subset_Ico_self ht)).1) hx
      (hcd2_max p.2 ht p.1 hx).1 (hsol₁.2.2.2.2.2.2.2.1 p.2 ht₁ p.1 hx).1
    obtain ⟨hgV, hlV⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ.isOpen
      (fun y hy ↦ (heq_on y (subset_closure hy) p.2 (Ioo_subset_Ico_self ht)).2) hx
      (hcd2_max p.2 ht p.1 hx).2 (hsol₁.2.2.2.2.2.2.2.1 p.2 ht₁ p.1 hx).2
    exact ⟨hgU, hlU, hgV, hlV⟩
  have hsol₁_T := isChemotaxisClassicalSol_mono hsol₁ hT hT_lt_T₁.le
  refine ⟨hT,
    fun _ _ ↦ dite_eq_right hn0,
    fun _ _ ↦ dite_eq_right hn0,
    fun x hx t ht ↦ (heq_on x hx t ht).1 ▸ hsol₁_T.2.2.2.1 x hx t ht,
    fun x hx t ht ↦ (heq_on x hx t ht).2 ▸ hsol₁_T.2.2.2.2.1 x hx t ht,
    hsol₁_T.2.2.2.2.2.1.congr fun p hp ↦ (heq_on p.1 hp.1 p.2 hp.2).1,
    hsol₁_T.2.2.2.2.2.2.1.congr fun p hp ↦ (heq_on p.1 hp.1 p.2 hp.2).2,
    hcd2_max,
    hsol₁_T.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_max p hp).1,
    hsol₁_T.2.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_max p hp).2.2.1,
    hsol₁_T.2.2.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_max p hp).2.1,
    hsol₁_T.2.2.2.2.2.2.2.2.2.2.2.1.congr fun p hp ↦ (hjet_max p hp).2.2.2,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ν hν ↦ ?_⟩
  · have hev : u_max x =ᶠ[𝓝 t] u₁ x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (heq_on x (subset_closure hx) s (Ioo_subset_Ico_self hs)).1
    have hdiv : TauCeti.PDE.divVec (fun y ↦ (u₁ y t * Φ (v₁ y t)) •
        gradient (fun z ↦ v₁ z t) y) x =
        TauCeti.PDE.divVec (fun y ↦ (u_max y t * Φ (v_max y t)) •
          gradient (fun z ↦ v_max z t) y) x := by
      have hfl : (fun y ↦ (u₁ y t * Φ (v₁ y t)) • gradient (fun z ↦ v₁ z t) y) =ᶠ[𝓝 x]
          (fun y ↦ (u_max y t * Φ (v_max y t)) • gradient (fun z ↦ v_max z t) y) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        rw [(heq_on y (subset_closure hy) t (Ioo_subset_Ico_self ht)).1,
          (heq_on y (subset_closure hy) t (Ioo_subset_Ico_self ht)).2,
          (hjet_max (y, t) ⟨subset_closure hy, ht⟩).2.2.1]
      exact divVec_congr_nhds hfl
    refine ((hsol₁_T.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ht).congr_of_eventuallyEq hev
      ).congr_deriv ?_
    rw [← (hjet_max (x, t) ⟨subset_closure hx, ht⟩).2.1, hdiv,
      (heq_on x (subset_closure hx) t (Ioo_subset_Ico_self ht)).1,
      (heq_on x (subset_closure hx) t (Ioo_subset_Ico_self ht)).2]
  · have hev : v_max x =ᶠ[𝓝 t] v₁ x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (heq_on x (subset_closure hx) s (Ioo_subset_Ico_self hs)).2
    refine ((hsol₁_T.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx t ht).congr_of_eventuallyEq hev
      ).congr_deriv ?_
    rw [← (hjet_max (x, t) ⟨subset_closure hx, ht⟩).2.2.2,
      (heq_on x (subset_closure hx) t (Ioo_subset_Ico_self ht)).1,
      (heq_on x (subset_closure hx) t (Ioo_subset_Ico_self ht)).2]
  · rw [(hjet_max (x, t) ⟨frontier_subset_closure hx, ht⟩).1,
      (hjet_max (x, t) ⟨frontier_subset_closure hx, ht⟩).2.2.1]
    exact hsol₁_T.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx t ht ν hν

/-- **Maximal classical well-posedness and `L^∞ × W^{1,q}` blow-up alternative on smooth connected
domains (`0 ≤ α`)**. -/
theorem chemotaxis_wellposedness_connected_nonneg {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀) :
    ∃ (Tmax : ℝ≥0∞) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 < Tmax ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
        IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T ∧
        (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v x t) ∧
        (∃ K : ℝ≥0, ∀ t ∈ Ico 0 T,
          domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) ≤ K)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax →
        Tendsto (fun t : ℝ ↦ domainBlowupNorm Ω q u v t) (𝓝[<] T) (𝓝 ⊤)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
        ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u' v' T →
            ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t) := by
  classical
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩ_ne : Ω.Nonempty := (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨Mu₀_raw, hMu₀_raw⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hu₀_cont
  obtain ⟨Mv₀_raw, hMv₀_raw⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hv₀_cont
  obtain ⟨x_min, hx_min, hmin₀⟩ := hΩb.isCompact_closure.exists_isMinOn hΩ_ne.closure hv₀_cont
  let η₀_init : ℝ := v₀ x_min
  have hη₀_pos : 0 < η₀_init := hv₀_pos x_min hx_min
  obtain ⟨δ_init, hδ_init, hLoc_init⟩ :=
    exists_local_classical_chemotaxis_connected_nonneg hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg hf_nn hg_nn
      (le_max_left 0 Mu₀_raw) hη₀_pos (le_max_left η₀_init Mv₀_raw) ENNReal.toReal_nonneg
  obtain ⟨u_init, v_init, hsol_init⟩ := hLoc_init hu₀_cont
    (fun x hx ↦ ⟨hu₀_nn x hx,
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMu₀_raw x hx)).trans
        (le_max_right 0 _)⟩)
    hv₀_cont
    (fun x hx ↦ ⟨hmin₀ hx,
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMv₀_raw x hx)).trans
        (le_max_right η₀_init _)⟩)
    (ENNReal.ofReal_toReal (domainW1pENorm_lt_top_iff.mpr hv₀_w1q).ne).ge
  let S_hor : Set ℝ :=
    {T : ℝ | 0 < T ∧ ∃ u v, IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T}
  have hδ_mem : δ_init ∈ S_hor := ⟨hδ_init, u_init, v_init, hsol_init⟩
  let Tmax : ℝ≥0∞ := sSup (ENNReal.ofReal '' S_hor)
  have hTmax_pos : 0 < Tmax :=
    (ENNReal.ofReal_pos.mpr hδ_init).trans_le (le_sSup ⟨δ_init, hδ_mem, rfl⟩)
  have hex_gt : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal t < Tmax → ∃ T ∈ S_hor, t < T := by
    intro t _ hlt
    obtain ⟨_, ⟨T, hT_mem, rfl⟩, hlt_T⟩ := lt_sSup_iff.mp hlt
    exact ⟨T, hT_mem, (ENNReal.ofReal_lt_ofReal_iff hT_mem.1).mp hlt_T⟩
  obtain ⟨u_max, v_max, hinit_max0, hsol_of_lt⟩ := chemotaxis_glue_maximal_lt hn hΩ hd₁ hd₂ hα_nn
    hq hΦ hf hg hf_nn hg_nn hv₀_cont hv₀_pos hv₀_w1q (S_hor := S_hor) (Tmax := Tmax) rfl hex_gt
  obtain ⟨lam₁_v, C_init, C_forc, hlam_v, hCinit_pos, hCforc_pos, hDuh_v⟩ :=
    lq_grad_duhamel_scalar_forcing_bound hn hΩ hq
  have hloc_all : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
      IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u_max v_max T ∧
      (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v_max x t) ∧
      (∃ K : ℝ≥0, ∀ t ∈ Ico 0 T,
        domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v_max x t) ≤ K) := by
    intro T hT hlt_T
    obtain ⟨T₁, hT₁_mem, hT_lt_T₁⟩ := hex_gt hT.le hlt_T
    have hT₁_lt_Tmax : ENNReal.ofReal ((T + T₁) / 2) < Tmax := calc
      ENNReal.ofReal ((T + T₁) / 2) < ENNReal.ofReal T₁ :=
        (ENNReal.ofReal_lt_ofReal_iff hT₁_mem.1).mpr (by linarith)
      _ ≤ Tmax := le_sSup ⟨T₁, hT₁_mem, rfl⟩
    let T_mid := (T + T₁) / 2
    have hTmid_pos : 0 < T_mid := by dsimp [T_mid]; linarith
    have hT_lt_mid : T < T_mid := by dsimp [T_mid]; linarith
    have hsol_mid := hsol_of_lt T_mid hTmid_pos hT₁_lt_Tmax
    have hsol_T := isChemotaxisClassicalSol_mono hsol_mid hT hT_lt_mid.le
    obtain ⟨η_T, hη_pos, hη_le⟩ :=
      chemotaxis_chemical_lower_bound hn hΩb hΩ_ne hd₂ hg_nn hv₀_cont hv₀_pos hsol_T
    have hKcpt : IsCompact (closure Ω ×ˢ Icc 0 T) := hΩb.isCompact_closure.prod isCompact_Icc
    have hIcc_sub : Icc 0 T ⊆ Ico 0 T_mid := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT_lt_mid⟩
    obtain ⟨Mv_sup, hMv_sup⟩ := hKcpt.exists_bound_of_continuousOn
      (hsol_mid.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIcc_sub))
    let G_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦ g (u_max x s) (v_max x s)
    have hG_cont : ContinuousOn (Function.uncurry G_fn) (closure Ω ×ˢ Ico 0 T_mid) :=
      hg.continuous.comp_continuousOn
        (hsol_mid.2.2.2.2.2.1.prodMk hsol_mid.2.2.2.2.2.2.1)
    obtain ⟨MG_sup, hMG_sup⟩ := hKcpt.exists_bound_of_continuousOn
      (hG_cont.mono (prod_mono Subset.rfl hIcc_sub))
    let Mv' := max 0 Mv_sup
    let MG' := max 0 MG_sup
    let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
    have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let M_gr : ℝ := C_init * (domainW1pENorm Ω (ENNReal.ofReal q) v₀).toReal +
      C_forc * (C_vol * MG') *
        (d₂⁻¹ * PaperLib.Analysis.NonlinearParabolicRegularity.duhamelKernelIntegral
          (1 / 2) lam₁_v)
    have hMgr_nn : 0 ≤ M_gr := add_nonneg (mul_nonneg hCinit_pos.le ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg hCforc_pos.le (mul_nonneg hCvol_pos.le (le_max_left 0 _)))
        (mul_nonneg (inv_nonneg.mpr hd₂.le)
          (PaperLib.Analysis.NonlinearParabolicRegularity.duhamelKernelIntegral_pos
            (by norm_num) hlam_v).le))
    let K_real : ℝ := max (domainW1pENorm Ω (ENNReal.ofReal q) v₀).toReal (C_vol * Mv' + M_gr)
    have hK_nn : 0 ≤ K_real := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
    let K_nn : ℝ≥0 := ⟨K_real, hK_nn⟩
    have hK_coe : (K_nn : ℝ≥0∞) = ENNReal.ofReal K_real :=
      (ENNReal.ofReal_eq_coe_nnreal hK_nn).symm
    refine ⟨hsol_T, ⟨η_T, hη_pos, hη_le⟩, ⟨K_nn, fun t ht ↦ ?_⟩⟩
    rw [hK_coe]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hf0 : (fun x ↦ v_max x 0) = v₀ := funext fun x ↦ (hinit_max0 x).2
      rw [hf0, ← ENNReal.ofReal_toReal (domainW1pENorm_lt_top_iff.mpr hv₀_w1q).ne]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · have ht_mid : t ∈ Ioo 0 T_mid := ⟨ht_pos, ht.2.trans hT_lt_mid⟩
      have hIcc_t : Icc 0 t ⊆ Ico 0 T_mid := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht_mid.2⟩
      have hIoo_t : Ioo 0 t ⊆ Ioo 0 T_mid := Ioo_subset_Ioo_right ht_mid.2.le
      let sl_s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ :=
        fun s x ↦ (x, s)
      have hsl_cont : ∀ s, ContinuousOn (sl_s s) (closure Ω) :=
        fun _ ↦ continuousOn_id.prodMk continuousOn_const
      have hgrad_vt_cont : ContinuousOn (gradient (fun x ↦ v_max x t)) (closure Ω) :=
        (hsol_mid.2.2.2.2.2.2.2.2.2.1.comp (hsl_cont t) fun x hx ↦ ⟨hx, ht_mid⟩).congr
          fun _ _ ↦ rfl
      have hG_slice_cont : ∀ s ∈ Ioo 0 t, ContinuousOn (fun x ↦ G_fn x s) (closure Ω) :=
        fun s hs ↦ (hG_cont.comp (hsl_cont s)
          fun x hx ↦ ⟨hx, hIcc_t (Ioo_subset_Icc_self hs)⟩).congr fun _ _ ↦ rfl
      have hMG_bd : ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, |G_fn x s| ≤ MG' := fun s hs x hx ↦ by
        have h1 : |G_fn x s| ≤ MG_sup := by
          simpa [Real.norm_eq_abs] using hMG_sup (x, s) ⟨hx, hs.1.le, hs.2.le.trans ht.2.le⟩
        exact h1.trans (le_max_right 0 _)
      have hMv_bd : ∀ x ∈ closure Ω, |v_max x t| ≤ Mv' := fun x hx ↦ by
        have h1 : |v_max x t| ≤ Mv_sup := by
          simpa [Real.norm_eq_abs] using hMv_sup (x, t) ⟨hx, ht.1, ht.2.le⟩
        exact h1.trans (le_max_right 0 _)
      have hgr_t := (hDuh_v hd₂ hα_nn ht_pos (mul_nonneg hCvol_pos.le (le_max_left 0 _))
        hv₀_cont hv₀_w1q (hsol_mid.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIcc_t))
        hsol_mid.2.2.1 (fun s hs x hx ↦ (hsol_mid.2.2.2.2.2.2.2.1 s (hIoo_t hs) x hx).2)
        (fun x hx ↦ (hsol_mid.2.2.2.2.2.2.2.1 t ht_mid x hx).2.of_le one_le_two)
        hgrad_vt_cont
        (hsol_mid.2.2.2.2.2.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIoo_t))
        (fun x hx s hs ν hν ↦ (hsol_mid.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx s (hIoo_t hs) ν hν).2)
        (hG_cont.mono (prod_mono Subset.rfl (Ioo_subset_Icc_self.trans hIcc_t)))
        (fun x hx s hs ↦ hsol_mid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx s (hIoo_t hs))
        (fun s hs ↦ norm_continuousOnClosureToLp_le_sup hΩb hq1 (le_max_left 0 _)
          (hG_slice_cont s hs) (hMG_bd s hs))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (min_le_right (t + d₂ ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
            (d₂⁻¹ * PaperLib.Analysis.NonlinearParabolicRegularity.duhamelKernelIntegral
              (1 / 2) lam₁_v))
          (mul_nonneg hCforc_pos.le (mul_nonneg hCvol_pos.le (le_max_left 0 _)))))
      exact (domainW1pENorm_le_of_c1_closure hΩb hq1 (le_max_left 0 _) hMgr_nn
        (fun x hx ↦ (hsol_mid.2.2.2.2.2.2.2.1 t ht_mid x hx).2.of_le one_le_two)
        hgrad_vt_cont hMv_bd hgr_t).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨C_mor, hCmor_pos, hMor⟩ := exists_morrey_sup_bound_of_w1q hn hΩb hq
  refine ⟨Tmax, u_max, v_max, hTmax_pos, hloc_all, fun T hT hT_eq ↦ ?_,
    fun T hT hT_le u' v' hsol' ↦ ?_⟩
  · by_contra hnot_tend
    have hsol_T : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u_max v_max T :=
      isChemotaxisClassicalSol_of_forall_lt_aux hT fun T' hT' ↦
        hsol_of_lt T' hT'.1 (hT_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hT).mpr hT'.2)
    obtain ⟨η_T, hηT_pos, hηT_le⟩ :=
      chemotaxis_chemical_lower_bound hn hΩb hΩ_ne hd₂ hg_nn hv₀_cont hv₀_pos hsol_T
    rw [ENNReal.tendsto_nhds_top_iff_nnreal] at hnot_tend
    push Not at hnot_tend
    obtain ⟨M_nn, hM_freq⟩ := hnot_tend
    let M : ℝ := (M_nn : ℝ)
    have hM_nonneg : 0 ≤ M := M_nn.coe_nonneg
    let M_v_ball : ℝ := max η_T (C_mor * M)
    obtain ⟨δ', hδ'_pos, hLoc_ball⟩ :=
      exists_local_classical_chemotaxis_connected_nonneg hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg
        hf_nn hg_nn hM_nonneg hηT_pos (le_max_left _ _) hM_nonneg
    let t_low : ℝ := max (T / 2) (T - δ' / 2)
    have ht_low_lt : t_low < T := max_lt (half_lt_self hT) (by linarith)
    have hex_ts : ∃ t_s ∈ Ioo t_low T, domainBlowupNorm Ω q u_max v_max t_s ≤ (M_nn : ℝ≥0∞) := by
      by_contra hall_gt
      exact hM_freq (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_low_lt)
        fun t_s hts hle ↦ hall_gt ⟨t_s, hts, hle⟩)
    obtain ⟨t_s, hts_mem, hts_bd⟩ := hex_ts
    have hts_pos : 0 < t_s := (half_pos hT).trans_le ((le_max_left _ _).trans hts_mem.1.le)
    have hts_lt : t_s < T := hts_mem.2
    have hT_lt_ext : T < t_s + δ' := by
      have : T - δ' / 2 < t_s := (le_max_right _ _).trans_lt hts_mem.1
      linarith
    have hu_lp_le : eLpNorm (fun x ↦ u_max x t_s) ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal M :=
      le_self_add.trans (hts_bd.trans_eq ENNReal.ofReal_coe_nnreal.symm)
    have hv_w1q_le : domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v_max x t_s) ≤
        ENNReal.ofReal M :=
      le_add_self.trans (hts_bd.trans_eq ENNReal.ofReal_coe_nnreal.symm)
    have hu_ts_cont : ContinuousOn (fun x ↦ u_max x t_s) (closure Ω) :=
      hsol_T.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hts_pos.le, hts_lt⟩
    have hv_ts_cont : ContinuousOn (fun x ↦ v_max x t_s) (closure Ω) :=
      hsol_T.2.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hts_pos.le, hts_lt⟩
    have hu_ts_le : ∀ x ∈ closure Ω, u_max x t_s ≤ M :=
      le_on_closure_of_eLpNorm_top_le hΩ.isOpen hM_nonneg hu_ts_cont hu_lp_le
    have hv_ts_mem : MemDomainW1p Ω (ENNReal.ofReal q) (fun x ↦ v_max x t_s) :=
      domainW1pENorm_lt_top_iff.mp (hv_w1q_le.trans_lt ENNReal.ofReal_lt_top)
    have hv_ts_le : ∀ x ∈ closure Ω, v_max x t_s ≤ M_v_ball := fun x hx ↦ calc
      v_max x t_s ≤ |v_max x t_s| := le_abs_self _
      _ ≤ C_mor * (domainW1pENorm Ω (ENNReal.ofReal q) (fun y ↦ v_max y t_s)).toReal :=
          hMor _ hv_ts_cont hv_ts_mem x hx
      _ ≤ C_mor * M := mul_le_mul_of_nonneg_left
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hv_w1q_le).trans_eq
            (ENNReal.toReal_ofReal hM_nonneg)) hCmor_pos.le
      _ ≤ M_v_ball := le_max_right _ _
    obtain ⟨u_ext, v_ext, hext_sol⟩ := hLoc_ball hu_ts_cont
      (fun x hx ↦ ⟨hsol_T.2.2.2.1 x hx t_s ⟨hts_pos.le, hts_lt⟩, hu_ts_le x hx⟩)
      hv_ts_cont (fun x hx ↦ ⟨hηT_le t_s ⟨hts_pos.le, hts_lt⟩ x hx, hv_ts_le x hx⟩) hv_w1q_le
    obtain ⟨u_full, v_full, hfull_sol⟩ := chemotaxis_overlap_extend hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg
      hf_nn hg_nn hts_pos hts_lt hT_lt_ext hv_ts_mem hsol_T hext_sol
    have hmem_full : t_s + δ' ∈ S_hor := ⟨by linarith, u_full, v_full, hfull_sol⟩
    have hle_sup : ENNReal.ofReal (t_s + δ') ≤ ENNReal.ofReal T :=
      hT_eq ▸ le_sSup ⟨t_s + δ', hmem_full, rfl⟩
    exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle_sup) hT_lt_ext
  · have hsol_T : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u_max v_max T :=
      isChemotaxisClassicalSol_of_forall_lt_aux hT fun T' hT' ↦
        hsol_of_lt T' hT'.1 (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hT'.2).trans_le hT_le)
    exact chemotaxis_classical_uniqueness_connected hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg hf_nn hg_nn
      hv₀_cont hv₀_pos hv₀_w1q hsol' hsol_T

/-- **Maximal classical well-posedness and `L^∞ × W^{1,q}` blow-up alternative on smooth connected
domains for arbitrary `α : ℝ`**. -/
theorem chemotaxis_wellposedness_connected {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀) :
    ∃ (Tmax : ℝ≥0∞) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 < Tmax ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
        IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T ∧
        (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v x t) ∧
        (∃ K : ℝ≥0, ∀ t ∈ Ico 0 T,
          domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) ≤ K)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax →
        Tendsto (fun t : ℝ ↦ domainBlowupNorm Ω q u v t) (𝓝[<] T) (𝓝 ⊤)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
        ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u' v' T →
            ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t) := by
  let α' : ℝ := max α 0
  have hα'_nn : 0 ≤ α' := le_max_right α 0
  have hα_le : α ≤ α' := le_max_left α 0
  let g' : ℝ → ℝ → ℝ := fun u v ↦ g u v + (α' - α) * v
  have hg'_cd : ContDiff ℝ 2 (Function.uncurry g') := by
    have hfun : Function.uncurry g' = fun p : ℝ × ℝ ↦ Function.uncurry g p + (α' - α) * p.2 :=
      funext fun _ ↦ rfl
    rw [hfun]
    exact hg.add (contDiff_const.mul contDiff_snd)
  have hg'_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g' u v := fun u hu v hv ↦
    add_nonneg (hg_nn u hu v hv) (mul_nonneg (sub_nonneg.mpr hα_le) hv.le)
  have hsol_iff : ∀ {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ},
      IsChemotaxisClassicalSol Ω d₁ d₂ α' Φ f g' u₀ v₀ u v T ↔
        IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T := by
    intro u v T
    have h_ode : ∀ x s, d₂ * Δ (fun y ↦ v y s) x - α' * v x s + g' (u x s) (v x s) =
        d₂ * Δ (fun y ↦ v y s) x - α * v x s + g (u x s) (v x s) := fun _ _ ↦ by
      dsimp only [g']; ring
    constructor <;>
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ <;>
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun x hx s hs ↦ ?_, h15⟩
    · rw [← h_ode]; exact h14 x hx s hs
    · rw [h_ode]; exact h14 x hx s hs
  obtain ⟨Tmax, u, v, hTmax, hloc, hblow, huniq⟩ :=
    chemotaxis_wellposedness_connected_nonneg hn hΩ hd₁ hd₂ hα'_nn hq hΦ hf hg'_cd hf_nn hg'_nn
      hu₀_cont hu₀_nn hv₀_cont hv₀_pos hv₀_w1q
  exact ⟨Tmax, u, v, hTmax,
    fun T hT hlt ↦ ⟨hsol_iff.mp (hloc T hT hlt).1, (hloc T hT hlt).2⟩,
    hblow,
    fun T hT hle u' v' h' ↦ huniq T hT hle u' v' (hsol_iff.mpr h')⟩

end MaximalContinuation

end PaperLib.Analysis.PDE

end
