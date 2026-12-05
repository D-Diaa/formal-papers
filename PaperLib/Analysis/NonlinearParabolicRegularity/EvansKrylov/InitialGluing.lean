module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Piecewise Smooth Gluing and Parabolic Jet Propagation at `t = 0`

This helper module establishes piecewise smooth gluing across `{t = 0}` and unique space-time jet
propagation at `t = 0` for smooth solutions of `∂_t u = F(x, t, u, ∇ u, D² u)`, used by
`InitialExtension.lean`.

## Main declarations

* `TauCeti.PDE.iteratedFDeriv_const_zero`: vanishing of all iterated Fréchet derivatives of the
  constant zero map.
* `TauCeti.PDE.iteratedFDeriv_eq_of_eq_on_pos`, `TauCeti.PDE.iteratedDeriv_eq_of_eq_on_pos`:
  uniqueness of iterated derivatives at `t = 0` from agreement on `t > 0`.
* `TauCeti.PDE.contDiffAt_piecewise_zero_nat`, `TauCeti.PDE.contDiffAt_piecewise_zero`:
  finite-order (`C^k`) and smooth (`C^∞`) piecewise gluing across `{t = 0}` for functions whose
  `iteratedFDeriv` jets match along `V × {0}`.
* `TauCeti.PDE.deriv_slice_eq_fderiv_zero_one`, `TauCeti.PDE.contDiffAt_deriv_slice`,
  `TauCeti.PDE.contDiffAt_jetTuple`: time-slice derivative and spatial 2-jet smoothness helpers.
* `TauCeti.PDE.iteratedFDeriv_eq_of_parabolic_pde_at_zero`: two `C^∞` solutions on `V × [0, δ]`
  of the same smooth equation `∂_t u = F(x, t, u, ∇ u, D² u)` on `V × (0, δ]` with identical
  initial values along `V × {0}` have identical space-time `iteratedFDeriv` jets of all orders
  along `V × {0}`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Set Topology
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet5 (n : ℕ) := Euc n × ℝ × ℝ × Euc n × Mat n

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma natCast_ne_infty (k : ℕ) : (k : WithTop ℕ∞) ≠ ∞ := by simp

/-- All iterated real Fréchet derivatives of the constant zero map `E → F` between real normed
spaces vanish at every point. -/
lemma iteratedFDeriv_const_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (fun _ : E ↦ (0 : F)) x = 0 := by
  cases m with
  | zero => ext; simp
  | succ m =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) m.succ_ne_zero (0 : F)) x

/-! ### Section 1: Piecewise `C^∞` gluing across `{t = 0}` -/
section PiecewiseGluing

private lemma iteratedFDeriv_eq_of_open_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x₀ : E} {m : ℕ} {P : Set E}
    {seq : ℕ → E} (hP : IsOpen P) (hseq_mem : ∀ k, seq k ∈ P)
    (hseq_lim : Tendsto seq atTop (𝓝 x₀)) (hf : ContDiffAt ℝ m f x₀) (hg : ContDiffAt ℝ m g x₀)
    (heq : ∀ᶠ z in 𝓝 x₀, z ∈ P → f z = g z) :
    iteratedFDeriv ℝ m f x₀ = iteratedFDeriv ℝ m g x₀ := by
  obtain ⟨s, hs_sub, hs_open, hxs⟩ := _root_.mem_nhds_iff.mp heq
  have hev_seq : (fun k ↦ iteratedFDeriv ℝ m f (seq k)) =ᶠ[atTop]
      (fun k ↦ iteratedFDeriv ℝ m g (seq k)) := by
    filter_upwards [hseq_lim.eventually (hs_open.mem_nhds hxs)] with k hk
    exact ((Filter.eventuallyEq_iff_exists_mem.mpr ⟨s ∩ P,
      (hs_open.inter hP).mem_nhds ⟨hk, hseq_mem k⟩,
      fun w hw ↦ hs_sub hw.1 hw.2⟩).iteratedFDeriv ℝ m).eq_of_nhds
  exact tendsto_nhds_unique ((hf.continuousAt_iteratedFDeriv le_rfl).tendsto.comp hseq_lim)
    (((hg.continuousAt_iteratedFDeriv le_rfl).tendsto.comp hseq_lim).congr' hev_seq.symm)

/-- Two maps `f, g : EuclideanSpace ℝ (Fin n) × ℝ → F` into a real normed space that are `C^m` at
`(x, 0)` and agree for `t > 0` in a neighborhood of `(x, 0)` have the same `m`-th iterated Fréchet
derivative at `(x, 0)`. -/
lemma iteratedFDeriv_eq_of_eq_on_pos {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : EuclideanSpace ℝ (Fin n) × ℝ → F}
    {x : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hf : ContDiffAt ℝ m f (x, 0)) (hg : ContDiffAt ℝ m g (x, 0))
    (heq : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 (x, (0 : ℝ)), 0 < z.2 → f z = g z) :
    iteratedFDeriv ℝ m f (x, 0) = iteratedFDeriv ℝ m g (x, 0) :=
  iteratedFDeriv_eq_of_open_seq (P := {w : Euc n × ℝ | 0 < w.2})
    (seq := fun k ↦ (x, 1 / ((k : ℝ) + 1))) (isOpen_lt continuous_const continuous_snd)
    (fun _ ↦ show (0 : ℝ) < 1 / _ by positivity)
    (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat) hf hg heq

/-- Two maps `f, g : ℝ → G` into a real normed space that are `C^j` at `0` and agree for `t > 0`
in a neighborhood of `0` have the same `j`-th iterated derivative at `0`. -/
lemma iteratedDeriv_eq_of_eq_on_pos {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : ℝ → G} {j : ℕ} (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0)
    (heq : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < t → f t = g t) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have h := iteratedFDeriv_eq_of_open_seq (P := {w : ℝ | 0 < w})
    (seq := fun k ↦ 1 / ((k : ℝ) + 1)) (isOpen_lt continuous_const continuous_id)
    (fun _ ↦ show (0 : ℝ) < 1 / _ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat hf hg heq
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, h]

/-- Finite-order piecewise `C^k` gluing across `{t = 0}`: if `u₁` and `u₂` are `C^k` at `(y, 0)`
for every `y` in an open set `V`, `x ∈ V`, and their `iteratedFDeriv` jets of all orders `j ≤ k`
agree along `V × {0}`, then the piecewise map equal to `u₁` for `t < 0` and `u₂` for `t ≥ 0` is
`C^k` at `(x, 0)`. -/
lemma contDiffAt_piecewise_zero_nat {n : ℕ} :
    ∀ (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {V : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
      {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → F}, IsOpen V → x ∈ V →
      (∀ y ∈ V, ContDiffAt ℝ k u₁ (y, 0)) → (∀ y ∈ V, ContDiffAt ℝ k u₂ (y, 0)) →
      (∀ j ≤ k, ∀ y ∈ V, iteratedFDeriv ℝ j u₁ (y, 0) = iteratedFDeriv ℝ j u₂ (y, 0)) →
      ContDiffAt ℝ k (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ if z.2 < 0 then u₁ z else u₂ z) (x, 0)
  | 0, F, _, _, V, x, u₁, u₂, hV, hx, hu₁, hu₂, hjet => by
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨s₁, hs₁, hc₁⟩ := contDiffAt_zero.mp (Nat.cast_zero (R := WithTop ℕ∞) ▸ hu₁ x hx)
    obtain ⟨s₂, hs₂, hc₂⟩ := contDiffAt_zero.mp (Nat.cast_zero (R := WithTop ℕ∞) ▸ hu₂ x hx)
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem ((hV.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩) (Filter.inter_mem hs₁ hs₂))
    refine ⟨W, hW_open.mem_nhds hxW, fun z hz ↦ ContinuousAt.continuousWithinAt ?_⟩
    have hca₁ := (hc₁.mono (fun w hw ↦ (hW_sub hw).2.1) z hz).continuousAt (hW_open.mem_nhds hz)
    have hca₂ := (hc₂.mono (fun w hw ↦ (hW_sub hw).2.2) z hz).continuousAt (hW_open.mem_nhds hz)
    rcases lt_trichotomy z.2 0 with hlt | heq0 | hgt
    · exact hca₁.congr <| by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with w hw
        simp [hw]
    · have hval : u₁ z = u₂ z := by
        rw [show z = (z.1, 0) from Prod.ext rfl heq0]
        simpa only [iteratedFDeriv_zero_apply] using
          congrArg (fun L ↦ L Fin.elim0) (hjet 0 le_rfl z.1 (hW_sub hz).1.1)
      rw [Metric.continuousAt_iff] at hca₁ hca₂ ⊢
      intro ε hε; obtain ⟨δ₁, hδ₁, h1⟩ := hca₁ ε hε; obtain ⟨δ₂, hδ₂, h2⟩ := hca₂ ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
      simp only [heq0, lt_self_iff_false, ↓reduceIte]; split_ifs with hlt
      · rw [← hval]; exact h1 (lt_of_lt_of_le hw (min_le_left _ _))
      · exact h2 (lt_of_lt_of_le hw (min_le_right _ _))
    · exact hca₂.congr <| by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with w hw
        simp [not_lt.mpr hw.le]
  | k + 1, F, _, _, V, x, u₁, u₂, hV, hx, hu₁, hu₂, hjet => by
    let g : Euc n × ℝ → F := fun z ↦ if z.2 < 0 then u₁ z else u₂ z
    let g' : Euc n × ℝ → (Euc n × ℝ) →L[ℝ] F :=
      fun z ↦ if z.2 < 0 then fderiv ℝ u₁ z else fderiv ℝ u₂ z
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨g', Filter.Eventually.exists_mem ?_, ?_⟩
    · filter_upwards [(hu₁ x hx).eventually (natCast_ne_infty (k + 1)),
        (hu₂ x hx).eventually (natCast_ne_infty (k + 1)),
        (hV.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩] with z hz₁ hz₂ hzV
      have hd₁ := hz₁.differentiableAt (by simp); have hd₂ := hz₂.differentiableAt (by simp)
      rcases lt_trichotomy z.2 0 with hlt | heq0 | hgt
      · simpa [g', hlt] using hd₁.hasFDerivAt.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with w hw
          simp [hw])
      · have hz_eq : z = (z.1, 0) := Prod.ext rfl heq0
        have hval : u₁ z = u₂ z := by
          rw [hz_eq]; simpa only [iteratedFDeriv_zero_apply] using
            congrArg (fun L ↦ L Fin.elim0) (hjet 0 (Nat.zero_le _) z.1 hzV.1)
        have hder : fderiv ℝ u₁ z = fderiv ℝ u₂ z := by
          rw [hz_eq]; refine ContinuousLinearMap.ext fun v ↦ ?_
          simpa only [iteratedFDeriv_one_apply] using
            congrArg (fun L ↦ L (fun _ ↦ v)) (hjet 1 (Nat.succ_le_succ (Nat.zero_le k)) z.1 hzV.1)
        have h1 : HasFDerivAt u₁ (fderiv ℝ u₂ z) z := hder ▸ hd₁.hasFDerivAt
        have h2 : HasFDerivAt u₂ (fderiv ℝ u₂ z) z := hd₂.hasFDerivAt
        have hgd : HasFDerivAt g (fderiv ℝ u₂ z) z := by
          rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h1 h2 ⊢
          intro c hc; filter_upwards [h1 hc, h2 hc] with w hw₁ hw₂
          rw [show g z = u₂ z by simp [g, heq0]]
          by_cases hlt : w.2 < 0
          · simpa [g, hlt, ← hval] using hw₁
          · simpa [g, hlt] using hw₂
        simpa [g', heq0] using hgd
      · simpa [g', not_lt.mpr hgt.le] using hd₂.hasFDerivAt.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with w hw
          simp [not_lt.mpr hw.le])
    · refine contDiffAt_piecewise_zero_nat k hV hx
        (fun y hy ↦ (hu₁ y hy).fderiv_right (m := k) (by norm_cast))
        (fun y hy ↦ (hu₂ y hy).fderiv_right (m := k) (by norm_cast)) (fun j hj y hy ↦ ?_)
      have hsucc := hjet (j + 1) (Nat.add_le_add_right hj 1) y hy
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
        Function.comp_apply, Function.comp_apply] at hsucc
      exact (continuousMultilinearCurryRightEquiv' ℝ j (Euc n × ℝ) F).symm.injective hsucc

/-- Piecewise `C^∞` gluing across `{t = 0}`: if `u₁` and `u₂` are `C^∞` at `(y, 0)` for all `y` in
an open set `V`, `x ∈ V`, and their `iteratedFDeriv` jets match to all orders along `V × {0}`,
then the piecewise map equal to `u₁` for `t < 0` and `u₂` for `t ≥ 0` is `C^∞` at `(x, 0)`. -/
theorem contDiffAt_piecewise_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → F}
    (hV : IsOpen V) (hx : x ∈ V)
    (hu₁ : ∀ y ∈ V, ContDiffAt ℝ ∞ u₁ (y, 0)) (hu₂ : ∀ y ∈ V, ContDiffAt ℝ ∞ u₂ (y, 0))
    (hjet : ∀ m : ℕ, ∀ y ∈ V, iteratedFDeriv ℝ m u₁ (y, 0) = iteratedFDeriv ℝ m u₂ (y, 0)) :
    ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ if z.2 < 0 then u₁ z else u₂ z) (x, 0) :=
  contDiffAt_infty.mpr fun k ↦ contDiffAt_piecewise_zero_nat k hV hx
    (fun y hy ↦ (hu₁ y hy).of_le (natCast_le_infty k))
    (fun y hy ↦ (hu₂ y hy).of_le (natCast_le_infty k)) (fun j _ y hy ↦ hjet j y hy)

end PiecewiseGluing

/-! ### Section 2: Unique jet propagation from the parabolic PDE at `t = 0` -/
section JetPropagation

variable {n : ℕ}

private def timeDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Euc n × ℝ → G) (z : Euc n × ℝ) : G := fderiv ℝ f z (0, 1)

private def spaceDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Euc n) (f : Euc n × ℝ → G) (z : Euc n × ℝ) : G := fderiv ℝ f z (v, 0)

private lemma contDiffAt_timeDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc n × ℝ → G} {z : Euc n × ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (timeDeriv f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_spaceDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Euc n) {f : Euc n × ℝ → G} {z : Euc n × ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (spaceDeriv v f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_timeDeriv_iterate_nat {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : Euc n × ℝ} : ∀ (r m : ℕ) {φ : Euc n × ℝ → G},
      ContDiffAt ℝ ((r + m : ℕ) : WithTop ℕ∞) φ z → ContDiffAt ℝ m (timeDeriv^[r] φ) z
  | 0, _, _, hφ => by simpa using hφ
  | r + 1, m, φ, hφ => by
    rw [Function.iterate_succ_apply']
    exact ((contDiffAt_timeDeriv_iterate_nat r (m + 1)
      (hφ.of_le (by norm_cast; omega))).fderiv_right (m := m) (by norm_cast)).clm_apply
      contDiffAt_const

private lemma contDiffAt_timeDeriv_iterate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc n × ℝ → G} {z : Euc n × ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    ∀ j : ℕ, ContDiffAt ℝ ∞ (timeDeriv^[j] f) z
  | 0 => hf
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiffAt_timeDeriv (contDiffAt_timeDeriv_iterate hf j)

private lemma fderiv_apply_const_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : E → E →L[ℝ] G} {z : E}
    (hL : DifferentiableAt ℝ L z) (a b : E) : fderiv ℝ (fun y ↦ L y a) z b = fderiv ℝ L z b a := by
  have hcomp := (ContinuousLinearMap.apply ℝ G a).hasFDerivAt.comp z hL.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ G a) ∘ L) z b = _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    congrArg (fun T ↦ T b) hcomp.fderiv

private lemma timeDeriv_iterate_spaceDeriv_comm_nat {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (v : Euc n) :
    ∀ (k : ℕ) {h : Euc n × ℝ → G} {w : Euc n × ℝ},
      ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h w →
      timeDeriv^[k] (spaceDeriv v h) w = spaceDeriv v (timeDeriv^[k] h) w
  | 0, _, _, _ => rfl
  | k + 1, h, w, hw => by
    have hev_eq : timeDeriv^[k] (spaceDeriv v h) =ᶠ[𝓝 w] spaceDeriv v (timeDeriv^[k] h) := by
      filter_upwards [hw.eventually (natCast_ne_infty (k + 2))] with y hy
      exact timeDeriv_iterate_spaceDeriv_comm_nat v k (hy.of_le (by norm_cast; omega))
    have hcd_k := contDiffAt_timeDeriv_iterate_nat k 2 (hw.of_le (by norm_cast))
    have hfd_diff := (hcd_k.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show timeDeriv (timeDeriv^[k] (spaceDeriv v h)) w =
        timeDeriv (spaceDeriv v (timeDeriv^[k] h)) w by simp only [timeDeriv, hev_eq.fderiv_eq]]
    change fderiv ℝ (fun y ↦ fderiv ℝ (timeDeriv^[k] h) y (v, 0)) w (0, 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (timeDeriv^[k] h) y (0, 1)) w (v, 0)
    rw [fderiv_apply_const_eq hfd_diff (v, 0) (0, 1), fderiv_apply_const_eq hfd_diff (0, 1) (v, 0)]
    exact (hcd_k.isSymmSndFDerivAt (by simp)).eq (0, 1) (v, 0)

private lemma spaceDeriv_eq_fderiv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Euc n) {f : Euc n × ℝ → G} {x : Euc n} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    spaceDeriv v f (x, t) = fderiv ℝ (fun y ↦ f (y, t)) x v := by
  have hcomp : HasFDerivAt (fun y ↦ f (y, t))
      ((fderiv ℝ f (x, t)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
  simpa only [spaceDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] using (congrArg (fun L ↦ L v) hcomp.fderiv).symm

private lemma timeDeriv_eq_deriv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc n × ℝ → G} {x : Euc n} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    timeDeriv f (x, t) = deriv (fun s ↦ f (x, s)) t :=
  (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv.symm

/-- For a map `f : EuclideanSpace ℝ (Fin n) × ℝ → G` differentiable at `(x, t)`, the partial time
derivative `deriv (fun s ↦ f (x, s)) t` equals the Fréchet derivative `fderiv ℝ f (x, t) (0, 1)`. -/
lemma deriv_slice_eq_fderiv_zero_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : EuclideanSpace ℝ (Fin n) × ℝ → G} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x, t)) :
    deriv (fun s ↦ f (x, s)) t = fderiv ℝ f (x, t) (0, 1) :=
  (timeDeriv_eq_deriv_slice hf).symm

/-- If `f : EuclideanSpace ℝ (Fin n) × ℝ → G` is `C^∞` at `z`, then its partial time derivative
`(x, t) ↦ ∂_t f(x, t)` is `C^∞` at `z`. -/
lemma contDiffAt_deriv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : EuclideanSpace ℝ (Fin n) × ℝ → G} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ f (w.1, s)) w.2) z :=
  (contDiffAt_timeDeriv hf).congr_of_eventuallyEq (by
    filter_upwards [(hf.of_le (natCast_le_infty 1)).eventually (natCast_ne_infty 1)] with w hw
    exact (timeDeriv_eq_deriv_slice (hw.differentiableAt one_ne_zero)).symm)

private lemma iteratedDeriv_slice_eq_timeDeriv_iterate {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : Euc n × ℝ → G} {x : Euc n} {t : ℝ} :
    ∀ k : ℕ, ContDiffAt ℝ k f (x, t) →
      iteratedDeriv k (fun s ↦ f (x, s)) t = timeDeriv^[k] f (x, t)
  | 0, _ => rfl
  | k + 1, hf => by
    have hev_eq : iteratedDeriv k (fun s ↦ f (x, s)) =ᶠ[𝓝 t] (fun s ↦ timeDeriv^[k] f (x, s)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hf.eventually (natCast_ne_infty (k + 1)))] with s hs
      exact iteratedDeriv_slice_eq_timeDeriv_iterate k (hs.of_le (by norm_cast; omega))
    rw [iteratedDeriv_succ, hev_eq.deriv_eq, ← timeDeriv_eq_deriv_slice
      ((contDiffAt_timeDeriv_iterate_nat k 1 hf).differentiableAt one_ne_zero),
      Function.iterate_succ_apply']

private lemma iteratedFDeriv_eq_of_timeDeriv_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Set (Euc n)} (hV : IsOpen V) :
    ∀ (m : ℕ) {f₁ f₂ : Euc n × ℝ → G},
      (∀ x ∈ V, ContDiffAt ℝ ∞ f₁ (x, 0)) → (∀ x ∈ V, ContDiffAt ℝ ∞ f₂ (x, 0)) →
      (∀ j : ℕ, ∀ x ∈ V, timeDeriv^[j] f₁ (x, 0) = timeDeriv^[j] f₂ (x, 0)) →
      ∀ x ∈ V, iteratedFDeriv ℝ m f₁ (x, 0) = iteratedFDeriv ℝ m f₂ (x, 0)
  | 0, _, _, _, _, ht, x, hx => by
    ext; simpa only [iteratedFDeriv_zero_apply, Function.iterate_zero, id_eq] using ht 0 x hx
  | m + 1, f₁, f₂, hf₁, hf₂, ht, x, hx => by
    ext v; rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
    let w := v (Fin.last m)
    have hw_split : w = (w.1, (0 : ℝ)) + w.2 • ((0 : Euc n), (1 : ℝ)) := by ext <;> simp [w]
    have heval : ∀ {f : Euc n × ℝ → G}, ContDiffAt ℝ ∞ f (x, 0) →
        iteratedFDeriv ℝ m (fderiv ℝ f) (x, 0) (Fin.init v) w =
          iteratedFDeriv ℝ m (spaceDeriv w.1 f) (x, 0) (Fin.init v) +
            w.2 • iteratedFDeriv ℝ m (timeDeriv f) (x, 0) (Fin.init v) := by
      intro f hf; have hfd := hf.fderiv_right (m := ∞) (by simp)
      let e₁ := ContinuousLinearMap.apply ℝ G (w.1, (0 : ℝ))
      let e₂ := ContinuousLinearMap.apply ℝ G ((0 : Euc n), (1 : ℝ))
      change _ = iteratedFDeriv ℝ m (e₁ ∘ fderiv ℝ f) (x, 0) (Fin.init v) +
        w.2 • iteratedFDeriv ℝ m (e₂ ∘ fderiv ℝ f) (x, 0) (Fin.init v)
      rw [congrArg (fun L ↦ L (Fin.init v))
        (e₁.iteratedFDeriv_comp_left hfd (i := m) (natCast_le_infty m)),
        congrArg (fun L ↦ L (Fin.init v))
          (e₂.iteratedFDeriv_comp_left hfd (i := m) (natCast_le_infty m))]
      simp only [e₁, e₂, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, ← map_smul, ← map_add, ← hw_split]
    rw [heval (hf₁ x hx), heval (hf₂ x hx)]
    have hspace_eq : iteratedFDeriv ℝ m (spaceDeriv w.1 f₁) (x, 0) =
        iteratedFDeriv ℝ m (spaceDeriv w.1 f₂) (x, 0) := by
      refine iteratedFDeriv_eq_of_timeDeriv_eq hV m
        (fun y hy ↦ contDiffAt_spaceDeriv w.1 (hf₁ y hy))
        (fun y hy ↦ contDiffAt_spaceDeriv w.1 (hf₂ y hy)) (fun j y hy ↦ ?_) x hx
      have hevV : (fun u ↦ timeDeriv^[j] f₁ (u, 0)) =ᶠ[𝓝 y] (fun u ↦ timeDeriv^[j] f₂ (u, 0)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hy, fun u hu ↦ ht j u hu⟩
      rw [timeDeriv_iterate_spaceDeriv_comm_nat w.1 j ((hf₁ y hy).of_le (natCast_le_infty _)),
        timeDeriv_iterate_spaceDeriv_comm_nat w.1 j ((hf₂ y hy).of_le (natCast_le_infty _)),
        spaceDeriv_eq_fderiv_slice w.1
          ((contDiffAt_timeDeriv_iterate (hf₁ y hy) j).differentiableAt (by simp)),
        spaceDeriv_eq_fderiv_slice w.1
          ((contDiffAt_timeDeriv_iterate (hf₂ y hy) j).differentiableAt (by simp)), hevV.fderiv_eq]
    rw [hspace_eq, iteratedFDeriv_eq_of_timeDeriv_eq hV m
      (fun y hy ↦ contDiffAt_timeDeriv (hf₁ y hy)) (fun y hy ↦ contDiffAt_timeDeriv (hf₂ y hy))
      (fun j y hy ↦ by simpa only [← Function.iterate_succ_apply] using ht (j + 1) y hy) x hx]

private lemma gradient_slice_eq_sum_spaceDeriv {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry u) (x, t)) :
    gradient (fun y ↦ u y t) x =
      ∑ i : Fin n, spaceDeriv (EuclideanSpace.single i 1) (uncurry u) (x, t) •
        EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hcoord : (gradient (fun y ↦ u y t) x) j =
      fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single j 1) := by
    have hinner : inner ℝ (gradient (fun y ↦ u y t) x) (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single j 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using
      hinner
  rw [hcoord]; change fderiv ℝ (fun y ↦ uncurry u (y, t)) x (EuclideanSpace.single j 1) = _
  rw [← spaceDeriv_eq_fderiv_slice (EuclideanSpace.single j 1) hu]; simp [Pi.single_apply]

private lemma hessianMatrix_slice_eq_spaceDeriv {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, t)) (i j : Fin n) :
    hessianMatrix (fun y ↦ u y t) x i j =
      spaceDeriv (EuclideanSpace.single i 1)
        (spaceDeriv (EuclideanSpace.single j 1) (uncurry u)) (x, t) := by
  rw [hessianMatrix_apply]
  have hev_eq : (fun y ↦ fderiv ℝ (fun w ↦ u w t) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      (fun y ↦ spaceDeriv (EuclideanSpace.single j 1) (uncurry u) (y, t)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hu.eventually (natCast_ne_infty 2))] with y hy
    exact (spaceDeriv_eq_fderiv_slice (EuclideanSpace.single j 1)
      (hy.differentiableAt (by decide))).symm
  have hsd_diff : DifferentiableAt ℝ (spaceDeriv (EuclideanSpace.single j 1) (uncurry u)) (x, t) :=
    ((hu.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y t)) x :=
    ((hu.comp x (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right (m := 1)
      (by decide)).differentiableAt one_ne_zero
  rw [spaceDeriv_eq_fderiv_slice (EuclideanSpace.single i 1) hsd_diff, ← hev_eq.fderiv_eq,
    fderiv_apply_const_eq hfd_diff (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]

private def jetMap (u : Euc n → ℝ → ℝ) (z : Euc n × ℝ) : Jet5 n :=
  (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1)

/-- If `uncurry u` is `C^∞` at `z`, then its spatial 2-jet map
`(x, t) ↦ (x, t, u(x, t), ∇ u(x, t), D² u(x, t))` is `C^∞` at `z`. -/
lemma contDiffAt_jetTuple {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (w.1, w.2, u w.1 w.2, gradient (fun y ↦ u y w.2) w.1,
        hessianMatrix (fun y ↦ u y w.2) w.1)) z := by
  have hev2 := (hu.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2)
  have hgrad_cd : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ gradient (fun y ↦ u y w.2) w.1) z :=
    (ContDiffAt.sum fun i _ ↦ (contDiffAt_spaceDeriv (EuclideanSpace.single i 1) hu).smul
      contDiffAt_const).congr_of_eventuallyEq (by
        filter_upwards [hev2] with w hw
        exact gradient_slice_eq_sum_spaceDeriv (hw.differentiableAt (by decide)))
  have hhess_cd : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) z :=
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
      contDiffAt_spaceDeriv (EuclideanSpace.single i 1)
        (contDiffAt_spaceDeriv (EuclideanSpace.single j 1) hu)).congr_of_eventuallyEq (by
          filter_upwards [hev2] with w hw; ext i j; exact hessianMatrix_slice_eq_spaceDeriv hw i j)
  exact contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hu.prodMk (hgrad_cd.prodMk hhess_cd)))

private lemma iteratedFDeriv_comp_eq_of_iteratedFDeriv_eq {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → G} {γ₁ γ₂ : ℝ → E} {j : ℕ}
    (hh : ContDiffAt ℝ j h (γ₁ 0)) (hγ₁ : ContDiffAt ℝ j γ₁ 0) (hγ₂ : ContDiffAt ℝ j γ₂ 0)
    (heq : ∀ k ≤ j, iteratedFDeriv ℝ k γ₁ 0 = iteratedFDeriv ℝ k γ₂ 0) :
    iteratedFDeriv ℝ j (h ∘ γ₁) 0 = iteratedFDeriv ℝ j (h ∘ γ₂) 0 := by
  have h0 : γ₁ 0 = γ₂ 0 := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun L ↦ L Fin.elim0) (heq 0 (Nat.zero_le j))
  rw [iteratedFDeriv_comp hh hγ₁ le_rfl, iteratedFDeriv_comp (h0 ▸ hh) hγ₂ le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, h0]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpart : (fun i : Fin c.length ↦ ftaylorSeries ℝ γ₁ 0 (c.partSize i)) =
      (fun i : Fin c.length ↦ ftaylorSeries ℝ γ₂ 0 (c.partSize i)) :=
    funext fun i ↦ heq (c.partSize i) (c.partSize_le i)
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition, hpart]

private lemma iteratedDeriv_comp_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {φ : ℝ → E} {k : ℕ} {t : ℝ}
    (hφ : ContDiffAt ℝ k φ t) :
    L (iteratedDeriv k φ t) = iteratedDeriv k (fun s ↦ L (φ s)) t := by
  change _ = iteratedDeriv k (L ∘ φ) t
  simpa only [iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] using
    (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (L.iteratedFDeriv_comp_left hφ (i := k) le_rfl)).symm

private lemma iteratedDeriv_prod_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f₁ g₁ : ℝ → E₁} {f₂ g₂ : ℝ → E₂} {k : ℕ} {t : ℝ}
    (hf₁ : ContDiffAt ℝ k f₁ t) (hg₁ : ContDiffAt ℝ k g₁ t)
    (hf₂ : ContDiffAt ℝ k f₂ t) (hg₂ : ContDiffAt ℝ k g₂ t)
    (h1 : iteratedDeriv k f₁ t = iteratedDeriv k g₁ t)
    (h2 : iteratedDeriv k f₂ t = iteratedDeriv k g₂ t) :
    iteratedDeriv k (fun s ↦ (f₁ s, f₂ s)) t = iteratedDeriv k (fun s ↦ (g₁ s, g₂ s)) t :=
  Prod.ext
    ((iteratedDeriv_comp_clm (ContinuousLinearMap.fst ℝ E₁ E₂) (hf₁.prodMk hf₂)).trans
      (h1.trans (iteratedDeriv_comp_clm (ContinuousLinearMap.fst ℝ E₁ E₂) (hg₁.prodMk hg₂)).symm))
    ((iteratedDeriv_comp_clm (ContinuousLinearMap.snd ℝ E₁ E₂) (hf₁.prodMk hf₂)).trans
      (h2.trans (iteratedDeriv_comp_clm (ContinuousLinearMap.snd ℝ E₁ E₂) (hg₁.prodMk hg₂)).symm))

/-- Unique jet propagation at `t = 0` from a smooth evolution equation: let `V ⊆ ℝ^n` be open,
`0 < δ`, and `F` be `C^∞` on an open 2-jet domain `Ω_jet`. If `u₁, u₂` are `C^∞` at every point of
`V × [0, δ]`, have spatial 2-jets in `Ω_jet` on `V × [0, δ]`, solve
`∂_t u = F(x, t, u, ∇ u, D² u)` on `V × (0, δ]`, and agree at `t = 0` on `V`, then their space-time
`iteratedFDeriv` jets agree to every order `m : ℕ` along `V × {0}`. -/
theorem iteratedFDeriv_eq_of_parabolic_pde_at_zero {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {δ : ℝ}
    (hV : IsOpen V) (hδ : 0 < δ) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hu₁ : ∀ z ∈ V ×ˢ Icc 0 δ, ContDiffAt ℝ ∞ (uncurry u₁) z)
    (hu₂ : ∀ z ∈ V ×ˢ Icc 0 δ, ContDiffAt ℝ ∞ (uncurry u₂) z)
    (hinit : ∀ x ∈ V, u₁ x 0 = u₂ x 0)
    (hjet₁ : ∀ x ∈ V, ∀ t ∈ Icc 0 δ,
      (x, t, u₁ x t, gradient (fun y ↦ u₁ y t) x, hessianMatrix (fun y ↦ u₁ y t) x) ∈ Ω_jet)
    (hjet₂ : ∀ x ∈ V, ∀ t ∈ Icc 0 δ,
      (x, t, u₂ x t, gradient (fun y ↦ u₂ y t) x, hessianMatrix (fun y ↦ u₂ y t) x) ∈ Ω_jet)
    (hpde₁ : ∀ x ∈ V, ∀ t ∈ Ioc 0 δ, deriv (u₁ x) t =
      F x t (u₁ x t) (gradient (fun y ↦ u₁ y t) x) (hessianMatrix (fun y ↦ u₁ y t) x))
    (hpde₂ : ∀ x ∈ V, ∀ t ∈ Ioc 0 δ, deriv (u₂ x) t =
      F x t (u₂ x t) (gradient (fun y ↦ u₂ y t) x) (hessianMatrix (fun y ↦ u₂ y t) x)) :
    ∀ m : ℕ, ∀ x ∈ V,
      iteratedFDeriv ℝ m (uncurry u₁) (x, 0) = iteratedFDeriv ℝ m (uncurry u₂) (x, 0) := by
  let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have htime_all : ∀ j : ℕ, ∀ x ∈ V,
      timeDeriv^[j] (uncurry u₁) (x, 0) = timeDeriv^[j] (uncurry u₂) (x, 0) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · exact hinit
      · intro x hx
        have hu₁_0 := hu₁ (x, 0) ⟨hx, left_mem_Icc.mpr hδ.le⟩
        have hu₂_0 := hu₂ (x, 0) ⟨hx, left_mem_Icc.mpr hδ.le⟩
        have hsc : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (x, t)) 0 := contDiffAt_const.prodMk contDiffAt_id
        let γ₁ : ℝ → Jet5 n := fun t ↦ jetMap u₁ (x, t)
        let γ₂ : ℝ → Jet5 n := fun t ↦ jetMap u₂ (x, t)
        have hγ₁_cd : ContDiffAt ℝ ∞ γ₁ 0 := (contDiffAt_jetTuple hu₁_0).comp 0 hsc
        have hγ₂_cd : ContDiffAt ℝ ∞ γ₂ 0 := (contDiffAt_jetTuple hu₂_0).comp 0 hsc
        have hF₁ := (hF_sm (γ₁ 0) (hjet₁ x hx 0 (left_mem_Icc.mpr hδ.le))).contDiffAt
          (hΩ.mem_nhds (hjet₁ x hx 0 (left_mem_Icc.mpr hδ.le)))
        have hF₂ := (hF_sm (γ₂ 0) (hjet₂ x hx 0 (left_mem_Icc.mpr hδ.le))).contDiffAt
          (hΩ.mem_nhds (hjet₂ x hx 0 (left_mem_Icc.mpr hδ.le)))
        have htd_eq_F : ∀ {u : Euc n → ℝ → ℝ},
            (∀ z ∈ V ×ˢ Icc 0 δ, ContDiffAt ℝ ∞ (uncurry u) z) →
            (∀ x' ∈ V, ∀ t ∈ Ioc 0 δ, deriv (u x') t = F_flat (jetMap u (x', t))) →
            ContDiffAt ℝ ∞ (fun t ↦ F_flat (jetMap u (x, t))) 0 →
            timeDeriv^[j + 1] (uncurry u) (x, 0) =
              iteratedDeriv j (fun t ↦ F_flat (jetMap u (x, t))) 0 := fun hu hpde hFu ↦ by
          have hu_0 := hu (x, 0) ⟨hx, left_mem_Icc.mpr hδ.le⟩
          rw [Function.iterate_succ_apply, ← iteratedDeriv_slice_eq_timeDeriv_iterate j
            ((contDiffAt_timeDeriv hu_0).of_le (natCast_le_infty j))]
          refine iteratedDeriv_eq_of_eq_on_pos
            (((contDiffAt_timeDeriv hu_0).comp 0 hsc).of_le (natCast_le_infty j))
            (hFu.of_le (natCast_le_infty j)) ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with t ht htpos
          rw [timeDeriv_eq_deriv_slice ((hu (x, t) ⟨hx, htpos.le, ht.2.le⟩).differentiableAt
            (by simp))]; exact hpde x hx t ⟨htpos, ht.2.le⟩
        rw [htd_eq_F hu₁ hpde₁ (hF₁.comp 0 hγ₁_cd), htd_eq_F hu₂ hpde₂ (hF₂.comp 0 hγ₂_cd)]
        have hγ_eq : ∀ k ≤ j, iteratedFDeriv ℝ k γ₁ 0 = iteratedFDeriv ℝ k γ₂ 0 := fun k hk ↦ by
          rw [iteratedFDeriv_eq_equiv_comp, iteratedFDeriv_eq_equiv_comp,
            Function.comp_apply, Function.comp_apply]; congr 1
          have hkj : k < j + 1 := Nat.lt_succ_of_le hk
          have hsd_eq : ∀ (a : Fin n) (y : Euc n), y ∈ V →
              timeDeriv^[k] (spaceDeriv (EuclideanSpace.single a 1) (uncurry u₁)) (y, 0) =
                timeDeriv^[k] (spaceDeriv (EuclideanSpace.single a 1) (uncurry u₂)) (y, 0) :=
            fun a y hy ↦ by
              have hy₁ := hu₁ (y, 0) ⟨hy, left_mem_Icc.mpr hδ.le⟩
              have hy₂ := hu₂ (y, 0) ⟨hy, left_mem_Icc.mpr hδ.le⟩
              rw [timeDeriv_iterate_spaceDeriv_comm_nat _ k (hy₁.of_le (natCast_le_infty _)),
                timeDeriv_iterate_spaceDeriv_comm_nat _ k (hy₂.of_le (natCast_le_infty _)),
                spaceDeriv_eq_fderiv_slice _
                  ((contDiffAt_timeDeriv_iterate hy₁ k).differentiableAt (by simp)),
                spaceDeriv_eq_fderiv_slice _
                  ((contDiffAt_timeDeriv_iterate hy₂ k).differentiableAt (by simp)),
                (Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨V, hV.mem_nhds hy, fun w hw ↦ ih k hkj w hw⟩).fderiv_eq]
          have hc_u₁ := (hu₁_0.comp 0 hsc).of_le (natCast_le_infty k)
          have hc_u₂ := (hu₂_0.comp 0 hsc).of_le (natCast_le_infty k)
          have hc_g₁ := hγ₁_cd.snd.snd.snd.fst.of_le (natCast_le_infty k)
          have hc_g₂ := hγ₂_cd.snd.snd.snd.fst.of_le (natCast_le_infty k)
          have hc_h₁ := hγ₁_cd.snd.snd.snd.snd.of_le (natCast_le_infty k)
          have hc_h₂ := hγ₂_cd.snd.snd.snd.snd.of_le (natCast_le_infty k)
          have hu_eq : iteratedDeriv k (fun t ↦ u₁ x t) 0 = iteratedDeriv k (fun t ↦ u₂ x t) 0 := by
            change iteratedDeriv k (fun t ↦ uncurry u₁ (x, t)) 0 =
              iteratedDeriv k (fun t ↦ uncurry u₂ (x, t)) 0
            rw [iteratedDeriv_slice_eq_timeDeriv_iterate k (hu₁_0.of_le (natCast_le_infty k)),
              iteratedDeriv_slice_eq_timeDeriv_iterate k (hu₂_0.of_le (natCast_le_infty k))]
            exact ih k hkj x hx
          have hgrad_eq : iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₁ y t) x) 0 =
              iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₂ y t) x) 0 := by
            ext a
            have hco : ∀ {u : Euc n → ℝ → ℝ}, ContDiffAt ℝ ∞ (uncurry u) (x, 0) →
                (fun t ↦ EuclideanSpace.proj a (gradient (fun y ↦ u y t) x)) =ᶠ[𝓝 (0 : ℝ)]
                  (fun t ↦ spaceDeriv (EuclideanSpace.single a 1) (uncurry u) (x, t)) := by
              intro u hu0; filter_upwards [hsc.continuousAt.eventually
                ((hu0.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2))] with t ht
              change (gradient (fun y ↦ u y t) x) a = _
              rw [gradient_slice_eq_sum_spaceDeriv (ht.differentiableAt (by decide))]
              simp [Pi.single_apply]
            refine (iteratedDeriv_comp_clm (EuclideanSpace.proj a) hc_g₁).trans
              (((hco hu₁_0).iteratedDeriv k).eq_of_nhds.trans (Eq.trans ?_
                (((hco hu₂_0).iteratedDeriv k).eq_of_nhds.symm.trans
                  (iteratedDeriv_comp_clm (EuclideanSpace.proj a) hc_g₂).symm)))
            rw [iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ hu₁_0).of_le (natCast_le_infty k)),
              iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ hu₂_0).of_le (natCast_le_infty k))]
            exact hsd_eq a x hx
          have hhess_eq : iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₁ y t) x) 0 =
              iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₂ y t) x) 0 := by
            ext a b
            let entryCLM : Mat n →L[ℝ] ℝ := LinearMap.mkContinuous
              { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm M)
            have hen : ∀ {u : Euc n → ℝ → ℝ}, ContDiffAt ℝ ∞ (uncurry u) (x, 0) →
                (fun t ↦ entryCLM (hessianMatrix (fun y ↦ u y t) x)) =ᶠ[𝓝 (0 : ℝ)]
                  (fun t ↦ spaceDeriv (EuclideanSpace.single a 1)
                    (spaceDeriv (EuclideanSpace.single b 1) (uncurry u)) (x, t)) := by
              intro u hu0; filter_upwards [hsc.continuousAt.eventually
                ((hu0.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2))] with t ht
              exact hessianMatrix_slice_eq_spaceDeriv ht a b
            refine (iteratedDeriv_comp_clm entryCLM hc_h₁).trans
              (((hen hu₁_0).iteratedDeriv k).eq_of_nhds.trans (Eq.trans ?_
                (((hen hu₂_0).iteratedDeriv k).eq_of_nhds.symm.trans
                  (iteratedDeriv_comp_clm entryCLM hc_h₂).symm)))
            rw [iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ (contDiffAt_spaceDeriv _ hu₁_0)).of_le
                  (natCast_le_infty k)),
              iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ (contDiffAt_spaceDeriv _ hu₂_0)).of_le
                  (natCast_le_infty k)),
              timeDeriv_iterate_spaceDeriv_comm_nat _ k
                ((contDiffAt_spaceDeriv _ hu₁_0).of_le (natCast_le_infty _)),
              timeDeriv_iterate_spaceDeriv_comm_nat _ k
                ((contDiffAt_spaceDeriv _ hu₂_0).of_le (natCast_le_infty _)),
              spaceDeriv_eq_fderiv_slice _ ((contDiffAt_timeDeriv_iterate
                (contDiffAt_spaceDeriv _ hu₁_0) k).differentiableAt (by simp)),
              spaceDeriv_eq_fderiv_slice _ ((contDiffAt_timeDeriv_iterate
                (contDiffAt_spaceDeriv _ hu₂_0) k).differentiableAt (by simp)),
              (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hx, hsd_eq b⟩).fderiv_eq]
          exact iteratedDeriv_prod_eq contDiffAt_const contDiffAt_const
            (contDiffAt_id.prodMk (hc_u₁.prodMk (hc_g₁.prodMk hc_h₁)))
            (contDiffAt_id.prodMk (hc_u₂.prodMk (hc_g₂.prodMk hc_h₂))) rfl
            (iteratedDeriv_prod_eq contDiffAt_id contDiffAt_id
              (hc_u₁.prodMk (hc_g₁.prodMk hc_h₁)) (hc_u₂.prodMk (hc_g₂.prodMk hc_h₂)) rfl
              (iteratedDeriv_prod_eq hc_u₁ hc_u₂ (hc_g₁.prodMk hc_h₁) (hc_g₂.prodMk hc_h₂)
                hu_eq (iteratedDeriv_prod_eq hc_g₁ hc_g₂ hc_h₁ hc_h₂ hgrad_eq hhess_eq)))
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
        exact congrArg (fun L ↦ L (fun _ ↦ (1 : ℝ)))
          (iteratedFDeriv_comp_eq_of_iteratedFDeriv_eq (hF₁.of_le (natCast_le_infty j))
            (hγ₁_cd.of_le (natCast_le_infty j)) (hγ₂_cd.of_le (natCast_le_infty j)) hγ_eq)
  exact fun m x hx ↦ iteratedFDeriv_eq_of_timeDeriv_eq hV m
    (fun y hy ↦ hu₁ (y, 0) ⟨hy, left_mem_Icc.mpr hδ.le⟩)
    (fun y hy ↦ hu₂ (y, 0) ⟨hy, left_mem_Icc.mpr hδ.le⟩) htime_all x hx

end JetPropagation

end TauCeti.PDE

end
