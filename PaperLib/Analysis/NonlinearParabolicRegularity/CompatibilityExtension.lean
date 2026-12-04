module

public import PaperLib.Analysis.NonlinearParabolicRegularity.QSeeleyExtension

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Parabolic Compatibility Polynomials and Backward-in-Time Extensions

Provides the recursive formal time-Taylor polynomial `compatPoly` and smooth forcing
`compatForcing` for quasilinear parabolic PDEs `∂_t u = ∑ a_{ij}(x, u, ∇u) D²_{ij} u + b_ql`:
* `qlOp`, `SameTimeJet`, `sameTimeJet_comp_parJet`, `sameTimeJet_qlOp`.
* `compatPoly`, `compatPoly_eq_g_on_frontier`, `iteratedFDeriv_sub_compatPoly_eq_zero`.
* `compatForcing`, `contDiffOn_compatForcing`, `interior_backward_extension`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

/-! ### Section 3: Parabolic compatibility polynomial and smooth forcing -/

section CompatibilityPolynomial

/-- Quasilinear elliptic spatial operator
`(∑ i j, a_{ij}(x, u, ∇u) D²_{ij} u) + b_ql(x, u, ∇u)`. -/
@[expose] def qlOp
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, a x (u x t) (gradient (fun y ↦ u y t) x) i j *
    hessianMatrix (fun y ↦ u y t) x i j) +
  b_ql x (u x t) (gradient (fun y ↦ u y t) x)

@[simp] lemma qlOp_apply
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    qlOp a b_ql u x t =
      (∑ i, ∑ j, a x (u x t) (gradient (fun y ↦ u y t) x) i j *
        hessianMatrix (fun y ↦ u y t) x i j) +
      b_ql x (u x t) (gradient (fun y ↦ u y t) x) := rfl

/-- Two space-time functions agree to time-derivative order `k` (with arbitrary spatial
derivatives) at `(x₀, 0)`. -/
@[expose] def SameTimeJet (k : ℕ) (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ L : List (Option (Fin n)), L.count none ≤ k → qbPDeriv L f₁ x₀ 0 = qbPDeriv L f₂ x₀ 0

@[simp] lemma sameTimeJet_refl (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : SameTimeJet k f f x₀ := fun _ _ ↦ rfl

lemma SameTimeJet.symm {k : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : SameTimeJet k f₁ f₂ x₀) : SameTimeJet k f₂ f₁ x₀ :=
  fun L hL ↦ (h L hL).symm

lemma SameTimeJet.trans {k : ℕ} {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h₁ : SameTimeJet k f₁ f₂ x₀)
    (h₂ : SameTimeJet k f₂ f₃ x₀) : SameTimeJet k f₁ f₃ x₀ :=
  fun L hL ↦ (h₁ L hL).trans (h₂ L hL)

lemma SameTimeJet.of_le {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : SameTimeJet k₂ f₁ f₂ x₀) : SameTimeJet k₁ f₁ f₂ x₀ :=
  fun L hL ↦ h L (hL.trans hle)

private lemma contDiffAt_parDeriv1_top {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ ∞ (uncurry u) z) (d : Option (Fin n)) :
    ContDiffAt ℝ ∞ (uncurry (parDeriv1 d u)) z :=
  contDiffAt_parDeriv_top hu [d]

lemma contDiffAt_qlOp_top
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    ContDiffAt ℝ ∞ (uncurry (qlOp a b_ql u)) z := by
  refine contDiffAt_infty.mpr fun k ↦ ?_
  have hsum : ContDiffAt ℝ (k : ℕ) (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i, ∑ j, a w.1 (u w.1 w.2) (gradient (fun y ↦ u y w.2) w.1) i j *
        hessianMatrix (fun y ↦ u y w.2) w.1 i j) z := by
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    have ha_cd : ContDiffAt ℝ (k : ℕ) (fun w ↦ a w.1 (u w.1 w.2)
        (gradient (fun y ↦ u y w.2) w.1) i j) z :=
      contDiffAt_comp_parJet_nat (ha_sm i j) (hu.of_le (by simp))
    have hD2_cd : ContDiffAt ℝ (k : ℕ) (uncurry (qbPDeriv [some i, some j] u)) z :=
      contDiffAt_parDeriv_nat [some i, some j] (hu.of_le (by simp))
    have hev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        hessianMatrix (fun y ↦ u y w.2) w.1 i j) =ᶠ[𝓝 z]
        uncurry (qbPDeriv [some i, some j] u) := by
      filter_upwards [(hu.of_le (by simp) : ContDiffAt ℝ (2 : ℕ) _ _).eventually (by simp)] with
        w hw
      exact (parDeriv_some_some_eq_hessian hw i j).symm
    exact ha_cd.mul (hD2_cd.congr_of_eventuallyEq hev)
  have hb_cd : ContDiffAt ℝ (k : ℕ) (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      b_ql w.1 (u w.1 w.2) (gradient (fun y ↦ u y w.2) w.1)) z :=
    contDiffAt_comp_parJet_nat hb_sm (hu.of_le (by simp))
  exact hsum.add hb_cd

private lemma count_none_add_of_leibnizSplits {L L₁ L₂ : List (Option (Fin n))}
    (hp : (L₁, L₂) ∈ leibnizSplits L) :
    L₁.count none + L₂.count none = L.count none := by
  induction L generalizing L₁ L₂ with
  | nil =>
    change (L₁, L₂) ∈ [([], [])] at hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; simp
  | cons d L ih =>
    change (L₁, L₂) ∈ (leibnizSplits L).map (fun p ↦ (d :: p.1, p.2)) ++
      (leibnizSplits L).map (fun p ↦ (p.1, d :: p.2)) at hp
    simp only [List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
    rcases hp with ⟨a, b, hmem, rfl, rfl⟩ | ⟨a, b, hmem, rfl, rfl⟩
    · have h := ih hmem
      simp only [List.count_cons]; omega
    · have h := ih hmem
      simp only [List.count_cons]; omega

private lemma count_none_le_of_leibnizSplits {L L₁ L₂ : List (Option (Fin n))}
    (hp : (L₁, L₂) ∈ leibnizSplits L) :
    L₁.count none ≤ L.count none ∧ L₂.count none ≤ L.count none := by
  have h := count_none_add_of_leibnizSplits hp
  omega

/-- Smooth composition with `parJet` preserves `SameTimeJet k` at `(x₀, 0)`. -/
lemma sameTimeJet_comp_parJet {k : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf₁ : ContDiffAt ℝ ∞ (uncurry f₁) (x₀, 0)) (hf₂ : ContDiffAt ℝ ∞ (uncurry f₂) (x₀, 0))
    (hjet : SameTimeJet k f₁ f₂ x₀)
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    SameTimeJet k (fun x t ↦ Φ (parJet f₁ (x, t))) (fun x t ↦ Φ (parJet f₂ (x, t))) x₀ := by
  suffices hstrong : ∀ N : ℕ, ∀ Ψ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ Ψ → ∀ L : List (Option (Fin n)), L.length = N → L.count none ≤ k →
      qbPDeriv L (fun x t ↦ Ψ (parJet f₁ (x, t))) x₀ 0 =
        qbPDeriv L (fun x t ↦ Ψ (parJet f₂ (x, t))) x₀ 0 by
    intro L hL; exact hstrong L.length Φ hΦ L rfl hL
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Ψ hΨ L hlen hcnt
    rcases List.eq_nil_or_concat L with rfl | ⟨L', d, rfl⟩
    · simp only [qbPDeriv_nil]
      congr 1
      have hu : f₁ x₀ 0 = f₂ x₀ 0 := by simpa only [qbPDeriv_nil] using hjet [] (by simp)
      have hgrad : gradient (fun y ↦ f₁ y 0) x₀ = gradient (fun y ↦ f₂ y 0) x₀ := by
        rw [gradient_eq_sum_parDeriv1 (hf₁.differentiableAt (by simp)),
          gradient_eq_sum_parDeriv1 (hf₂.differentiableAt (by simp))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        simpa only [parDeriv_cons, qbPDeriv_nil] using hjet [some j] (by simp)
      exact Prod.ext rfl (Prod.ext hu hgrad)
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hlen
      rw [List.concat_eq_append, parDeriv_append, parDeriv_append]
      have hpar1 : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          qbPDeriv [d] f = parDeriv1 d f := fun f ↦ by
        funext x t; simp [parDeriv_cons, qbPDeriv_nil]
      rw [hpar1, hpar1]
      have hcd_comp : ∀ (Θ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ ∞ Θ → ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          ContDiffAt ℝ ∞ (uncurry f) (x₀, 0) →
          ContDiffAt ℝ (L'.length : ℕ) (uncurry (fun x t ↦ Θ (parJet f (x, t)))) (x₀, 0) :=
        fun Θ hΘ f hf ↦ contDiffAt_comp_parJet_nat hΘ (hf.of_le (by simp))
      cases d with
      | none =>
        have hcnt' : L'.count none + 1 ≤ k := by
          simpa only [List.concat_eq_append, List.count_append, List.count_singleton_self]
            using hcnt
        have heq_f : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            ContDiffAt ℝ ∞ (uncurry f) (x₀, 0) →
            qbPDeriv L' (parDeriv1 none (fun x t ↦ Ψ (parJet f (x, t)))) x₀ 0 =
              ((leibnizSplits L').map fun p ↦
                qbPDeriv p.1 (fun x t ↦ coeffDerivZ Ψ (parJet f (x, t))) x₀ 0 *
                qbPDeriv (p.2 ++ [none]) f x₀ 0).sum +
              ∑ j : Fin n, ((leibnizSplits L').map fun p ↦
                qbPDeriv p.1 (fun x t ↦ coeffDerivP Ψ j (parJet f (x, t))) x₀ 0 *
                qbPDeriv (p.2 ++ [none, some j]) f x₀ 0).sum := by
          intro f hf
          have hev_eq : uncurry (parDeriv1 none (fun x t ↦ Ψ (parJet f (x, t)))) =ᶠ[𝓝 (x₀, 0)]
              uncurry (fun x t ↦
                coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 none f x t +
                ∑ j : Fin n, coeffDerivP Ψ j (parJet f (x, t)) *
                  qbPDeriv [none, some j] f x t) :=
            ((hf.of_le (by simp) : ContDiffAt ℝ (2 : ℕ) _ _).eventually (by simp)).mono fun w hw ↦
              parDeriv1_comp_parJet_none hΨ hw
          have hself : qbPDeriv L' (parDeriv1 none (fun x t ↦ Ψ (parJet f (x, t)))) x₀ 0 =
              qbPDeriv L' (fun x t ↦
                coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 none f x t +
                ∑ j : Fin n, coeffDerivP Ψ j (parJet f (x, t)) *
                  qbPDeriv [none, some j] f x t) x₀ 0 :=
            (parDeriv_congr_eventually hev_eq L').self_of_nhds
          rw [hself]
          have hcdZ := hcd_comp (coeffDerivZ Ψ) (contDiff_coeffDerivZ hΨ) f hf
          have hcd_dt : ContDiffAt ℝ (L'.length : ℕ) (uncurry (parDeriv1 none f)) (x₀, 0) :=
            (contDiffAt_parDeriv1_top hf none).of_le (by simp)
          have hcdP : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivP Ψ j (parJet f (x, t)))) (x₀, 0) := fun j ↦
            hcd_comp (coeffDerivP Ψ j) (contDiff_coeffDerivP hΨ j) f hf
          have hcd_d2 : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (qbPDeriv [none, some j] f)) (x₀, 0) := fun j ↦
            contDiffAt_parDeriv_nat [none, some j] (hf.of_le (by simp))
          have hmul_cd : ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 none f x t))
              (x₀, 0) := hcdZ.mul hcd_dt
          have htermP : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivP Ψ j (parJet f (x, t)) *
                qbPDeriv [none, some j] f x t)) (x₀, 0) := fun j ↦ (hcdP j).mul (hcd_d2 j)
          have hsum_cd : ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ ∑ j : Fin n, coeffDerivP Ψ j (parJet f (x, t)) *
                qbPDeriv [none, some j] f x t)) (x₀, 0) := ContDiffAt.sum fun j _ ↦ htermP j
          rw [parDeriv_add L' hmul_cd hsum_cd, parDeriv_mul_eq L' hcdZ hcd_dt,
            parDeriv_finset_sum Finset.univ L' (fun j _ ↦ htermP j)]
          congr 1
          · congr 1
            refine List.map_congr_left fun p _ ↦ ?_
            rw [parDeriv_append, hpar1]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [parDeriv_mul_eq L' (hcdP j) (hcd_d2 j)]
            congr 1
            refine List.map_congr_left fun p _ ↦ ?_
            rw [parDeriv_append]
        rw [heq_f f₁ hf₁, heq_f f₂ hf₂]
        congr 1
        · congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hlen_p := (leibnizSplits_mem_props hp).1
          have hcnt_p := count_none_le_of_leibnizSplits hp
          rw [ih p.1.length (by omega) (coeffDerivZ Ψ) (contDiff_coeffDerivZ hΨ) p.1 rfl
            (by omega), hjet (p.2 ++ [none]) (by simp; omega)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hlen_p := (leibnizSplits_mem_props hp).1
          have hcnt_p := count_none_le_of_leibnizSplits hp
          rw [ih p.1.length (by omega) (coeffDerivP Ψ j) (contDiff_coeffDerivP hΨ j) p.1 rfl
            (by omega), hjet (p.2 ++ [none, some j]) (by simp; omega)]
      | some i =>
        have hcnt' : L'.count none ≤ k := by
          simpa only [List.concat_eq_append, List.count_append, List.count_singleton,
            beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] using hcnt
        have heq_f : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            ContDiffAt ℝ ∞ (uncurry f) (x₀, 0) →
            qbPDeriv L' (parDeriv1 (some i) (fun x t ↦ Ψ (parJet f (x, t)))) x₀ 0 =
              qbPDeriv L' (fun x t ↦ coeffDerivX Ψ i (parJet f (x, t))) x₀ 0 +
              ((leibnizSplits L').map fun p ↦
                qbPDeriv p.1 (fun x t ↦ coeffDerivZ Ψ (parJet f (x, t))) x₀ 0 *
                qbPDeriv (p.2 ++ [some i]) f x₀ 0).sum +
              ∑ j : Fin n, ((leibnizSplits L').map fun p ↦
                qbPDeriv p.1 (fun x t ↦ coeffDerivP Ψ j (parJet f (x, t))) x₀ 0 *
                qbPDeriv (p.2 ++ [some i, some j]) f x₀ 0).sum := by
          intro f hf
          have hev_eq : uncurry (parDeriv1 (some i) (fun x t ↦ Ψ (parJet f (x, t)))) =ᶠ[𝓝 (x₀, 0)]
              uncurry (fun x t ↦
                (coeffDerivX Ψ i (parJet f (x, t)) +
                  coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 (some i) f x t) +
                ∑ j : Fin n, coeffDerivP Ψ j (parJet f (x, t)) *
                  qbPDeriv [some i, some j] f x t) :=
            ((hf.of_le (by simp) : ContDiffAt ℝ (2 : ℕ) _ _).eventually (by simp)).mono fun w hw ↦
              parDeriv1_comp_parJet_some hΨ hw i
          have hself : qbPDeriv L' (parDeriv1 (some i) (fun x t ↦ Ψ (parJet f (x, t)))) x₀ 0 =
              qbPDeriv L' (fun x t ↦
                (coeffDerivX Ψ i (parJet f (x, t)) +
                  coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 (some i) f x t) +
                ∑ j : Fin n, coeffDerivP Ψ j (parJet f (x, t)) *
                  qbPDeriv [some i, some j] f x t) x₀ 0 :=
            (parDeriv_congr_eventually hev_eq L').self_of_nhds
          rw [hself]
          have hcdX := hcd_comp (coeffDerivX Ψ i) (contDiff_coeffDerivX hΨ i) f hf
          have hcdZ := hcd_comp (coeffDerivZ Ψ) (contDiff_coeffDerivZ hΨ) f hf
          have hcd_di : ContDiffAt ℝ (L'.length : ℕ) (uncurry (parDeriv1 (some i) f)) (x₀, 0) :=
            (contDiffAt_parDeriv1_top hf (some i)).of_le (by simp)
          have hcdP : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivP Ψ j (parJet f (x, t)))) (x₀, 0) := fun j ↦
            hcd_comp (coeffDerivP Ψ j) (contDiff_coeffDerivP hΨ j) f hf
          have hcd_d2 : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (qbPDeriv [some i, some j] f)) (x₀, 0) := fun j ↦
            contDiffAt_parDeriv_nat [some i, some j] (hf.of_le (by simp))
          have hmul_cd : ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 (some i) f x t))
              (x₀, 0) := hcdZ.mul hcd_di
          have hadd_cd : ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivX Ψ i (parJet f (x, t)) +
                coeffDerivZ Ψ (parJet f (x, t)) * parDeriv1 (some i) f x t))
              (x₀, 0) := hcdX.add hmul_cd
          have htermP : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ coeffDerivP Ψ j (parJet f (x, t)) *
                qbPDeriv [some i, some j] f x t)) (x₀, 0) := fun j ↦ (hcdP j).mul (hcd_d2 j)
          have hsum_cd : ContDiffAt ℝ (L'.length : ℕ)
              (uncurry (fun x t ↦ ∑ j : Fin n, coeffDerivP Ψ j (parJet f (x, t)) *
                qbPDeriv [some i, some j] f x t)) (x₀, 0) := ContDiffAt.sum fun j _ ↦ htermP j
          rw [parDeriv_add L' hadd_cd hsum_cd, parDeriv_add L' hcdX hmul_cd,
            parDeriv_mul_eq L' hcdZ hcd_di,
            parDeriv_finset_sum Finset.univ L' (fun j _ ↦ htermP j)]
          congr 1
          · congr 1
            congr 1
            refine List.map_congr_left fun p _ ↦ ?_
            rw [parDeriv_append, hpar1]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [parDeriv_mul_eq L' (hcdP j) (hcd_d2 j)]
            congr 1
            refine List.map_congr_left fun p _ ↦ ?_
            rw [parDeriv_append]
        rw [heq_f f₁ hf₁, heq_f f₂ hf₂]
        congr 1
        · congr 1
          · exact ih L'.length (by omega) (coeffDerivX Ψ i) (contDiff_coeffDerivX hΨ i) L' rfl
              hcnt'
          · congr 1
            refine List.map_congr_left fun p hp ↦ ?_
            have hlen_p := (leibnizSplits_mem_props hp).1
            have hcnt_p := count_none_le_of_leibnizSplits hp
            rw [ih p.1.length (by omega) (coeffDerivZ Ψ) (contDiff_coeffDerivZ hΨ) p.1 rfl
              (by omega), hjet (p.2 ++ [some i]) (by simp; omega)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hlen_p := (leibnizSplits_mem_props hp).1
          have hcnt_p := count_none_le_of_leibnizSplits hp
          rw [ih p.1.length (by omega) (coeffDerivP Ψ j) (contDiff_coeffDerivP hΨ j) p.1 rfl
            (by omega), hjet (p.2 ++ [some i, some j]) (by simp; omega)]

/-- The quasilinear spatial operator `qlOp a b_ql` preserves `SameTimeJet k` at `(x₀, 0)`. -/
lemma sameTimeJet_qlOp {k : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf₁ : ContDiffAt ℝ ∞ (uncurry f₁) (x₀, 0)) (hf₂ : ContDiffAt ℝ ∞ (uncurry f₂) (x₀, 0))
    (hjet : SameTimeJet k f₁ f₂ x₀) :
    SameTimeJet k (qlOp a b_ql f₁) (qlOp a b_ql f₂) x₀ := by
  intro L hL
  have heq_ql : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ContDiffAt ℝ ∞ (uncurry f) (x₀, 0) →
      qbPDeriv L (qlOp a b_ql f) x₀ 0 =
        (∑ i : Fin n, ∑ j : Fin n, ((leibnizSplits L).map fun p ↦
          qbPDeriv p.1 (fun x t ↦ a x (f x t) (gradient (fun y ↦ f y t) x) i j) x₀ 0 *
          qbPDeriv (p.2 ++ [some i, some j]) f x₀ 0).sum) +
        qbPDeriv L (fun x t ↦ b_ql x (f x t) (gradient (fun y ↦ f y t) x)) x₀ 0 := by
    intro f hf
    have hev : uncurry (qlOp a b_ql f) =ᶠ[𝓝 (x₀, 0)]
        uncurry (fun x t ↦
          (∑ i : Fin n, ∑ j : Fin n,
            a x (f x t) (gradient (fun y ↦ f y t) x) i j *
            qbPDeriv [some i, some j] f x t) +
          b_ql x (f x t) (gradient (fun y ↦ f y t) x)) :=
      ((hf.of_le (by simp) : ContDiffAt ℝ (2 : ℕ) _ _).eventually (by simp)).mono fun w hw ↦ by
        simp only [uncurry, qlOp_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [parDeriv_some_some_eq_hessian hw i j]
    have hself : qbPDeriv L (qlOp a b_ql f) x₀ 0 =
        qbPDeriv L (fun x t ↦
          (∑ i : Fin n, ∑ j : Fin n,
            a x (f x t) (gradient (fun y ↦ f y t) x) i j *
            qbPDeriv [some i, some j] f x t) +
          b_ql x (f x t) (gradient (fun y ↦ f y t) x)) x₀ 0 :=
      (parDeriv_congr_eventually hev L).self_of_nhds
    rw [hself]
    have ha_cd : ∀ i j : Fin n, ContDiffAt ℝ (L.length : ℕ)
        (uncurry (fun x t ↦ a x (f x t) (gradient (fun y ↦ f y t) x) i j)) (x₀, 0) :=
      fun i j ↦ contDiffAt_comp_parJet_nat (ha_sm i j) (hf.of_le (by simp))
    have hD2_cd : ∀ i j : Fin n, ContDiffAt ℝ (L.length : ℕ)
        (uncurry (qbPDeriv [some i, some j] f)) (x₀, 0) :=
      fun i j ↦ contDiffAt_parDeriv_nat [some i, some j] (hf.of_le (by simp))
    have hb_cd : ContDiffAt ℝ (L.length : ℕ)
        (uncurry (fun x t ↦ b_ql x (f x t) (gradient (fun y ↦ f y t) x))) (x₀, 0) :=
      contDiffAt_comp_parJet_nat hb_sm (hf.of_le (by simp))
    have hmul_ij : ∀ i j : Fin n, ContDiffAt ℝ (L.length : ℕ)
        (uncurry (fun x t ↦ a x (f x t) (gradient (fun y ↦ f y t) x) i j *
          qbPDeriv [some i, some j] f x t)) (x₀, 0) := fun i j ↦ (ha_cd i j).mul (hD2_cd i j)
    have hsum_i : ∀ i : Fin n, ContDiffAt ℝ (L.length : ℕ)
        (uncurry (fun x t ↦ ∑ j : Fin n, a x (f x t) (gradient (fun y ↦ f y t) x) i j *
          qbPDeriv [some i, some j] f x t)) (x₀, 0) := fun i ↦ ContDiffAt.sum fun j _ ↦ hmul_ij i j
    have hsum_all : ContDiffAt ℝ (L.length : ℕ)
        (uncurry (fun x t ↦ ∑ i : Fin n, ∑ j : Fin n,
          a x (f x t) (gradient (fun y ↦ f y t) x) i j *
            qbPDeriv [some i, some j] f x t)) (x₀, 0) := ContDiffAt.sum fun i _ ↦ hsum_i i
    rw [parDeriv_add L hsum_all hb_cd, parDeriv_finset_sum Finset.univ L (fun i _ ↦ hsum_i i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [parDeriv_finset_sum Finset.univ L (fun j _ ↦ hmul_ij i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [parDeriv_mul_eq L (ha_cd i j) (hD2_cd i j)]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    rw [parDeriv_append]
  rw [heq_ql f₁ hf₁, heq_ql f₂ hf₂]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hcnt := count_none_le_of_leibnizSplits hp
    have h1 : qbPDeriv p.1 (fun x t ↦ a x (f₁ x t) (gradient (fun y ↦ f₁ y t) x) i j) x₀ 0 =
        qbPDeriv p.1 (fun x t ↦ a x (f₂ x t) (gradient (fun y ↦ f₂ y t) x) i j) x₀ 0 :=
      sameTimeJet_comp_parJet hf₁ hf₂ hjet (ha_sm i j) p.1 (hcnt.1.trans hL)
    rw [h1, hjet (p.2 ++ [some i, some j]) (by simp; omega)]
  · exact sameTimeJet_comp_parJet hf₁ hf₂ hjet hb_sm L hL

private lemma parDeriv_sep_prod {φ : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hv : ContDiffAt ℝ ∞ v x₀) (L : List (Option (Fin n))) :
    qbPDeriv L (fun x t ↦ φ t * v x) x₀ t₀ =
      iteratedDeriv (L.count none) φ t₀ *
        qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ := by
  suffices hnat : ∀ (L : List (Option (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ),
      ContDiffAt ℝ (L.length : ℕ) v x₀ →
      qbPDeriv L (fun x t ↦ φ t * v x) x₀ t₀ =
        iteratedDeriv (L.count none) φ t₀ *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ from
    hnat L x₀ t₀ (hv.of_le (by simp))
  intro L
  induction L with
  | nil => intro x₀ t₀ _; simp [qbPDeriv_nil, iteratedDeriv_zero]
  | cons d L ih =>
    intro x₀ t₀ hv
    have hcd_v : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (L.length : ℕ) v x :=
      (hv.of_le (by exact_mod_cast Nat.le_succ L.length)).eventually (by simp)
    have hcd_L : ContDiffAt ℝ (1 : ℕ)
        (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀) := by
      have hflt : (L.filter (· ≠ none)).length ≤ L.length := List.length_filter_le _ _
      have hv_st : ContDiffAt ℝ ((1 + (L.filter (· ≠ none)).length : ℕ) : WithTop ℕ∞)
          (uncurry (fun x (_ : ℝ) ↦ v x)) (x₀, t₀) :=
        (hv.of_le (by exact_mod_cast (by rw [List.length_cons]; omega :
          1 + (L.filter (· ≠ none)).length ≤ (d :: L).length))).comp (x₀, t₀) contDiffAt_fst
      exact contDiffAt_parDeriv_nat (k := 1) (L.filter (· ≠ none)) hv_st
    have hev : uncurry (qbPDeriv L (fun x t ↦ φ t * v x)) =ᶠ[𝓝 (x₀, t₀)]
        uncurry (fun x t ↦ iteratedDeriv (L.count none) φ t *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x t) := by
      filter_upwards [continuous_fst.continuousAt.eventually hcd_v] with w hw
      exact ih w.1 w.2 hw
    have hindep : ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ),
        qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) y s =
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) y t₀ := by
      intro y s
      generalize hM : L.filter (· ≠ none) = M
      clear hM hev ih hcd_L hcd_v
      induction M generalizing y s t₀ with
      | nil => rfl
      | cons a M ihM =>
        simp only [parDeriv_cons]
        have hconst : uncurry (qbPDeriv M (fun x _ ↦ v x)) =
            fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              qbPDeriv M (fun x _ ↦ v x) w.1 0 := by
          funext w; exact ihM (t₀ := 0) (y := w.1) (s := w.2)
        change fderiv ℝ (uncurry (qbPDeriv M (fun x _ ↦ v x))) (y, s) (dirVec a) =
          fderiv ℝ (uncurry (qbPDeriv M (fun x _ ↦ v x))) (y, t₀) (dirVec a)
        rw [hconst]
        have hcomp : ∀ r : ℝ, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
            qbPDeriv M (fun x _ ↦ v x) w.1 0) (y, r) =
            (fderiv ℝ (fun x ↦ qbPDeriv M (fun z _ ↦ v z) x 0) y).comp
              (ContinuousLinearMap.fst ℝ _ ℝ) := fun r ↦ by
          by_cases hdiff : DifferentiableAt ℝ (fun x ↦ qbPDeriv M (fun z _ ↦ v z) x 0) y
          · exact (HasFDerivAt.comp (y, r) hdiff.hasFDerivAt
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt).fderiv
          · have hndiff : ¬ DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
                qbPDeriv M (fun z _ ↦ v z) w.1 0) (y, r) := by
              intro hd
              apply hdiff
              have hlin : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, r)) y :=
                differentiableAt_id.prodMk (differentiableAt_const r)
              exact hd.comp y hlin
            rw [fderiv_zero_of_not_differentiableAt hndiff,
              fderiv_zero_of_not_differentiableAt hdiff, ContinuousLinearMap.zero_comp]
        rw [hcomp s, hcomp t₀]
    rw [parDeriv_cons, parDeriv1_congr_eventually hev d]
    have hφ_cd : ContDiff ℝ ∞ (iteratedDeriv (L.count none) φ) := by
      refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ ↦ ?_
      have hit : ∀ r : ℕ, iteratedDeriv r (iteratedDeriv (L.count none) φ) =
          iteratedDeriv (r + L.count none) φ := fun r ↦ by
        induction r with
        | zero => simp [iteratedDeriv_zero]
        | succ r ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]
      rw [hit m]
      exact (hφ.of_le (by simp)).differentiable_iteratedDeriv' (m + L.count none)
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        iteratedDeriv (L.count none) φ w.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (iteratedDeriv (L.count none) φ) t₀)).comp
          (ContinuousLinearMap.snd ℝ _ ℝ)) (x₀, t₀) := by
      have hd : HasDerivAt (iteratedDeriv (L.count none) φ)
          (deriv (iteratedDeriv (L.count none) φ) t₀) t₀ :=
        (hφ_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
      exact hd.hasFDerivAt.comp (x₀, t₀)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
    have h2 : HasFDerivAt (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x)))
        (fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀))
        (x₀, t₀) :=
      (hcd_L.differentiableAt (by simp)).hasFDerivAt
    have hmul : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        iteratedDeriv (L.count none) φ w.2 *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) w.1 w.2) (x₀, t₀) =
        iteratedDeriv (L.count none) φ t₀ •
          fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀) +
        qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ •
          ((ContinuousLinearMap.toSpanSingleton ℝ
            (deriv (iteratedDeriv (L.count none) φ) t₀)).comp
            (ContinuousLinearMap.snd ℝ _ ℝ)) := (h1.mul h2).fderiv
    change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        iteratedDeriv (L.count none) φ w.2 *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) w.1 w.2) (x₀, t₀) (dirVec d) = _
    rw [hmul]
    change iteratedDeriv (L.count none) φ t₀ *
        fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀) (dirVec d) +
      qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ *
        ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (iteratedDeriv (L.count none) φ) t₀) (dirVec d).2 = _
    cases d with
    | none =>
      have hdt_zero : fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x)))
          (x₀, t₀) (dirVec none) = 0 := by
        have hconst : qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ =
            fun _ ↦ qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ :=
          funext fun t ↦ hindep x₀ t
        have := parDeriv1_none_eq_deriv (u := qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))
          (hcd_L.differentiableAt (by simp))
        change parDeriv1 none (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x)) x₀ t₀ = 0
        rw [this, hconst, deriv_const]
      rw [hdt_zero, mul_zero, zero_add]
      simp only [dirVec_none, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        List.count_cons_self, iteratedDeriv_succ, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, mul_comm]
    | some j =>
      simp only [dirVec_some, ContinuousLinearMap.toSpanSingleton_apply, zero_smul, mul_zero,
        add_zero, List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, List.filter_cons,
        ne_eq, not_false_eq_true, decide_true, parDeriv_cons]
      rfl

private lemma iteratedDeriv_tpow_div_fact (r m : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) 0 = if r = m then 1 else 0 := by
  have hfn : (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) =
      fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹) * t ^ m := by
    ext t; rw [div_eq_inv_mul]
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rcases lt_trichotomy r m with hlt | rfl | hgt
  · have hne : m - r ≠ 0 := by omega
    simp [hlt.ne, zero_pow hne]
  · have hpos : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp [Nat.descFactorial_self, inv_mul_cancel₀ hpos]
  · have hne : r ≠ m := hgt.ne'
    have hdesc : m.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
    simp [hne, hdesc]

private lemma parDeriv_spatial_at_zero {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ ∞ (uncurry g) (x₀, 0))
    {L : List (Option (Fin n))} (hsp : L.count none = 0) :
    qbPDeriv L (fun x _ ↦ g x 0) x₀ 0 = qbPDeriv L g x₀ 0 := by
  suffices hnat : ∀ (L : List (Option (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)),
      ContDiffAt ℝ (L.length : ℕ) (uncurry g) (x₀, 0) → L.count none = 0 →
      qbPDeriv L (fun x _ ↦ g x 0) x₀ 0 = qbPDeriv L g x₀ 0 from
    hnat L x₀ (hg.of_le (by simp)) hsp
  intro L
  induction L with
  | nil => intro x₀ _ _; simp [qbPDeriv_nil]
  | cons d L ih =>
    intro x₀ hg hsp
    cases d with
    | none => simp at hsp
    | some j =>
      have hsp' : L.count none = 0 := by simpa using hsp
      have hev_x : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (L.length : ℕ) (uncurry g) (x, 0) :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          ((hg.of_le (by exact_mod_cast Nat.le_succ L.length)).eventually (by simp))
      have hcongr : (fun y ↦ qbPDeriv L (fun x _ ↦ g x 0) y 0) =ᶠ[𝓝 x₀]
          (fun y ↦ qbPDeriv L g y 0) := hev_x.mono fun y hy ↦ ih y hy hsp'
      have hlen : ((1 + L.length : ℕ) : WithTop ℕ∞) =
          (((some j :: L).length : ℕ) : WithTop ℕ∞) := by
        congr 1; rw [List.length_cons]; omega
      have hg' : ContDiffAt ℝ (1 + L.length : ℕ) (uncurry g) (x₀, 0) := hlen ▸ hg
      have hcd1 : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L (fun x _ ↦ g x 0))) (x₀, 0) :=
        contDiffAt_parDeriv_nat (k := 1) L
          ((hg'.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).comp (x₀, 0) contDiffAt_fst)
      have hcd2 : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L g)) (x₀, 0) :=
        contDiffAt_parDeriv_nat (k := 1) L hg'
      simp only [parDeriv_cons]
      rw [parDeriv1_some_eq_fderiv (hcd1.differentiableAt (by simp)),
        parDeriv1_some_eq_fderiv (hcd2.differentiableAt (by simp)), hcongr.fderiv_eq]

/-- Recursive degree-`k` formal time-Taylor compatibility polynomial `P_k(x, t)` for
`∂_t u = qlOp a b_ql u` with initial datum `u₀`. -/
@[expose] def compatPoly
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0 => fun x _ ↦ u₀ x
  | k + 1 =>
    let P := compatPoly a b_ql u₀ k
    fun x t ↦ P x t + (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      qbPDeriv (List.replicate k none) (qlOp a b_ql P) x 0

@[simp] lemma compatPoly_zero
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    compatPoly a b_ql u₀ 0 x t = u₀ x := rfl

@[simp] lemma compatPoly_at_zero
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    compatPoly a b_ql u₀ k x 0 = u₀ x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [compatPoly, ih]

/-- Smoothness of `compatPoly a b_ql u₀ k` on `U_collar × ℝ`. -/
lemma contDiffAt_compatPoly
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀) (k : ℕ) (t₀ : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (compatPoly a b_ql u₀ k)) (x₀, t₀) := by
  induction k generalizing t₀ with
  | zero => exact hu₀.comp (x₀, t₀) contDiffAt_fst
  | succ k ih =>
    have hP0 := ih 0
    have hql0 := contDiffAt_qlOp_top ha_sm hb_sm hP0
    have hcoeff0 := contDiffAt_parDeriv_top hql0 (List.replicate k none)
    have hcoeff_x : ContDiffAt ℝ ∞
        (fun x ↦ qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0) x₀ :=
      hcoeff0.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hpoly_t : ContDiffAt ℝ ∞
        (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ w.2 ^ (k + 1) / ((k + 1).factorial : ℝ))
        (x₀, t₀) :=
      ((contDiff_id.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).contDiffAt.comp (x₀, t₀)
        contDiffAt_snd
    exact (ih t₀).add (hpoly_t.mul (hcoeff_x.comp (x₀, t₀) contDiffAt_fst))

private lemma parDeriv_compatPoly_high_zero
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀) :
    ∀ k : ℕ, ∀ L : List (Option (Fin n)), k < L.count none →
      qbPDeriv L (compatPoly a b_ql u₀ k) x₀ 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro L hL
    have hsep := parDeriv_sep_prod (t₀ := 0) (φ := fun _ ↦ (1 : ℝ)) (v := u₀) contDiff_const hu₀ L
    have h1 : (fun x t ↦ (1 : ℝ) * u₀ x) = compatPoly a b_ql u₀ 0 := by ext x t; simp
    rw [h1] at hsep
    rw [hsep]
    have hpow : iteratedDeriv (L.count none) (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
      have : (fun _ : ℝ ↦ (1 : ℝ)) = fun t : ℝ ↦ t ^ 0 / ((0 : ℕ).factorial : ℝ) := by ext; simp
      have hne : L.count none ≠ 0 := by omega
      rw [this, iteratedDeriv_tpow_div_fact]
      simp only [hne, ↓reduceIte]
    rw [hpow, zero_mul]
  | succ k ih =>
    intro L hL
    have hP_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ k 0
    have hcoeff_cd : ContDiffAt ℝ ∞
        (fun x ↦ qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0) x₀ :=
      (contDiffAt_parDeriv_top (contDiffAt_qlOp_top ha_sm hb_sm hP_cd)
        (List.replicate k none)).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hφ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
      (contDiff_id.pow (k + 1)).div_const _
    have hterm_cd : ContDiffAt ℝ ∞ (uncurry (fun x t ↦ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0)) (x₀, 0) :=
      (hφ_cd.contDiffAt.comp (x₀, 0) contDiffAt_snd).mul (hcoeff_cd.comp (x₀, 0) contDiffAt_fst)
    have hadd_eq : qbPDeriv L (compatPoly a b_ql u₀ (k + 1)) x₀ 0 =
        qbPDeriv L (compatPoly a b_ql u₀ k) x₀ 0 +
        qbPDeriv L (fun x t ↦ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0) x₀ 0 :=
      parDeriv_add L (hP_cd.of_le (by simp)) (hterm_cd.of_le (by simp))
    have hne : L.count none ≠ k + 1 := by omega
    rw [hadd_eq, ih L (by omega), zero_add, parDeriv_sep_prod hφ_cd hcoeff_cd L,
      iteratedDeriv_tpow_div_fact]
    simp only [hne, ↓reduceIte, zero_mul]

private lemma sameTimeJet_compatPoly_succ
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀) (k : ℕ) :
    SameTimeJet k (compatPoly a b_ql u₀ (k + 1)) (compatPoly a b_ql u₀ k) x₀ := by
  intro L hL
  have hP_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ k 0
  have hcoeff_cd : ContDiffAt ℝ ∞
      (fun x ↦ qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0) x₀ :=
    (contDiffAt_parDeriv_top (contDiffAt_qlOp_top ha_sm hb_sm hP_cd)
      (List.replicate k none)).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hφ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (contDiff_id.pow (k + 1)).div_const _
  have hterm_cd : ContDiffAt ℝ ∞ (uncurry (fun x t ↦ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0)) (x₀, 0) :=
    (hφ_cd.contDiffAt.comp (x₀, 0) contDiffAt_snd).mul (hcoeff_cd.comp (x₀, 0) contDiffAt_fst)
  have hadd_eq : qbPDeriv L (compatPoly a b_ql u₀ (k + 1)) x₀ 0 =
      qbPDeriv L (compatPoly a b_ql u₀ k) x₀ 0 +
      qbPDeriv L (fun x t ↦ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0) x₀ 0 :=
    parDeriv_add L (hP_cd.of_le (by simp)) (hterm_cd.of_le (by simp))
  have hne : L.count none ≠ k + 1 := by omega
  rw [hadd_eq, parDeriv_sep_prod hφ_cd hcoeff_cd L, iteratedDeriv_tpow_div_fact]
  simp only [hne, ↓reduceIte, zero_mul, add_zero]

private lemma perm_filter_append_replicate_none (L : List (Option (Fin n))) :
    L.Perm (L.filter (· ≠ none) ++ List.replicate (L.count none) none) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    cases d with
    | none =>
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.count_cons_self, List.replicate_succ]
      exact (ih.cons none).trans List.perm_middle.symm
    | some j =>
      simp only [List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
        List.count_cons, beq_iff_eq, add_zero, List.cons_append]
      exact ih.cons (some j)

/-- `compatPoly a b_ql u₀ K` satisfies the quasilinear PDE to time-order `K - 1` at `(x₀, 0)`. -/
lemma sameTimeJet_compatPoly_pde
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀) :
    ∀ k : ℕ, SameTimeJet k (parDeriv1 none (compatPoly a b_ql u₀ (k + 1)))
      (qlOp a b_ql (compatPoly a b_ql u₀ (k + 1))) x₀ := by
  intro k
  induction k with
  | zero =>
    intro L hL
    have hP0_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ 0 0
    have hP1_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ 1 0
    have hql0_cd := contDiffAt_qlOp_top ha_sm hb_sm hP0_cd
    have hcoeff_cd : ContDiffAt ℝ ∞
        (fun x ↦ qbPDeriv ([] : List (Option (Fin n))) (qlOp a b_ql (compatPoly a b_ql u₀ 0)) x 0)
        x₀ := hql0_cd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hφ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 1 / ((1 : ℕ).factorial : ℝ)) :=
      (contDiff_id.pow 1).div_const _
    have hterm_cd : ContDiffAt ℝ ∞ (uncurry (fun x t ↦ (t ^ 1 / ((1 : ℕ).factorial : ℝ)) *
        qbPDeriv ([] : List (Option (Fin n))) (qlOp a b_ql (compatPoly a b_ql u₀ 0)) x 0))
        (x₀, 0) :=
      (hφ_cd.contDiffAt.comp (x₀, 0) contDiffAt_snd).mul (hcoeff_cd.comp (x₀, 0) contDiffAt_fst)
    have hcnt0 : L.count none = 0 := by omega
    have hstep1 : qbPDeriv L (parDeriv1 none (compatPoly a b_ql u₀ 1)) x₀ 0 =
        qbPDeriv (L ++ [none]) (compatPoly a b_ql u₀ 1) x₀ 0 := by
      rw [parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
    have hadd_eq : qbPDeriv (L ++ [none]) (compatPoly a b_ql u₀ 1) x₀ 0 =
        qbPDeriv (L ++ [none]) (compatPoly a b_ql u₀ 0) x₀ 0 +
        qbPDeriv (L ++ [none]) (fun x t ↦ (t ^ 1 / ((1 : ℕ).factorial : ℝ)) *
          qbPDeriv ([] : List (Option (Fin n)))
            (qlOp a b_ql (compatPoly a b_ql u₀ 0)) x 0) x₀ 0 :=
      parDeriv_add (L ++ [none]) (hP0_cd.of_le (by simp)) (hterm_cd.of_le (by simp))
    rw [hstep1, hadd_eq,
      parDeriv_compatPoly_high_zero ha_sm hb_sm hu₀ 0 (L ++ [none]) (by simp), zero_add,
      parDeriv_sep_prod hφ_cd hcoeff_cd (L ++ [none])]
    have hcnt_app : (L ++ [none]).count none = 1 := by simp [hcnt0]
    have hfilt : (L ++ [none]).filter (· ≠ none) = L := by
      rw [List.filter_append]
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil]
      exact List.filter_eq_self.mpr fun a ha ↦ by
        simp only [decide_eq_true_eq]
        intro hnone; subst hnone
        have : 0 < L.count none := List.count_pos_iff.mpr ha
        omega
    rw [hcnt_app, iteratedDeriv_tpow_div_fact]
    simp only [↓reduceIte, one_mul, hfilt]
    have hpar_nil : (fun x (_ : ℝ) ↦
        qbPDeriv ([] : List (Option (Fin n))) (qlOp a b_ql (compatPoly a b_ql u₀ 0)) x 0) =
        fun x _ ↦ qlOp a b_ql (compatPoly a b_ql u₀ 0) x 0 := by ext x _; simp [qbPDeriv_nil]
    rw [hpar_nil, parDeriv_spatial_at_zero hql0_cd hcnt0]
    exact sameTimeJet_qlOp ha_sm hb_sm hP0_cd hP1_cd
      (sameTimeJet_compatPoly_succ ha_sm hb_sm hu₀ 0).symm L hL
  | succ k ih =>
    intro L hL
    have hPk1_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ (k + 1) 0
    have hPk2_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ (k + 2) 0
    have hjet_succ := sameTimeJet_compatPoly_succ ha_sm hb_sm hu₀ (k + 1)
    by_cases hlt : L.count none ≤ k
    · have h1 : qbPDeriv L (parDeriv1 none (compatPoly a b_ql u₀ (k + 2))) x₀ 0 =
          qbPDeriv L (parDeriv1 none (compatPoly a b_ql u₀ (k + 1))) x₀ 0 := by
        have ha : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            qbPDeriv L (parDeriv1 none f) x₀ 0 = qbPDeriv (L ++ [none]) f x₀ 0 := fun f ↦ by
          rw [parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
        rw [ha, ha]
        exact hjet_succ (L ++ [none]) (by simp; omega)
      rw [h1, ih L hlt]
      exact sameTimeJet_qlOp ha_sm hb_sm hPk1_cd hPk2_cd hjet_succ.symm L (by omega)
    · have heq : L.count none = k + 1 := by omega
      have hql_cd := contDiffAt_qlOp_top ha_sm hb_sm hPk1_cd
      have hrep_cd := contDiffAt_parDeriv_top hql_cd (List.replicate (k + 1) none)
      have hcoeff_cd : ContDiffAt ℝ ∞
          (fun x ↦ qbPDeriv (List.replicate (k + 1) none)
            (qlOp a b_ql (compatPoly a b_ql u₀ (k + 1))) x 0) x₀ :=
        hrep_cd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
      have hφ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
        (contDiff_id.pow (k + 2)).div_const _
      have hterm_cd : ContDiffAt ℝ ∞ (uncurry (fun x t ↦
          (t ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          qbPDeriv (List.replicate (k + 1) none)
            (qlOp a b_ql (compatPoly a b_ql u₀ (k + 1))) x 0)) (x₀, 0) :=
        (hφ_cd.contDiffAt.comp (x₀, 0) contDiffAt_snd).mul (hcoeff_cd.comp (x₀, 0) contDiffAt_fst)
      have hstep1 : qbPDeriv L (parDeriv1 none (compatPoly a b_ql u₀ (k + 2))) x₀ 0 =
          qbPDeriv (L ++ [none]) (compatPoly a b_ql u₀ (k + 2)) x₀ 0 := by
        rw [parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
      have hadd_eq : qbPDeriv (L ++ [none]) (compatPoly a b_ql u₀ (k + 2)) x₀ 0 =
          qbPDeriv (L ++ [none]) (compatPoly a b_ql u₀ (k + 1)) x₀ 0 +
          qbPDeriv (L ++ [none]) (fun x t ↦ (t ^ (k + 2) / ((k + 2).factorial : ℝ)) *
            qbPDeriv (List.replicate (k + 1) none)
              (qlOp a b_ql (compatPoly a b_ql u₀ (k + 1))) x 0) x₀ 0 :=
        parDeriv_add (L ++ [none]) (hPk1_cd.of_le (by simp)) (hterm_cd.of_le (by simp))
      rw [hstep1, hadd_eq,
        parDeriv_compatPoly_high_zero ha_sm hb_sm hu₀ (k + 1) (L ++ [none]) (by simp; omega),
        zero_add, parDeriv_sep_prod hφ_cd hcoeff_cd (L ++ [none])]
      have hcnt_app : (L ++ [none]).count none = k + 2 := by simp [heq]
      have hfilt : (L ++ [none]).filter (· ≠ none) = L.filter (· ≠ none) := by
        rw [List.filter_append]; simp
      have hsp_zero : (L.filter (· ≠ none)).count none = 0 := by
        rw [List.count_eq_zero]
        intro hmem; simp at hmem
      rw [hcnt_app, iteratedDeriv_tpow_div_fact]
      simp only [↓reduceIte, one_mul, hfilt]
      rw [parDeriv_spatial_at_zero hrep_cd hsp_zero, ← parDeriv_append]
      have hperm : (L.filter (· ≠ none) ++ List.replicate (k + 1) none).Perm L := by
        rw [← heq]; exact (perm_filter_append_replicate_none L).symm
      rw [qbPDeriv_perm hperm (hql_cd.of_le (by simp))]
      exact sameTimeJet_qlOp ha_sm hb_sm hPk1_cd hPk2_cd hjet_succ.symm L hL

/-- Uniqueness of the formal time-jet at `(x₀, 0)`: any smooth function matching `compatPoly` at
time-order `0` and solving the quasilinear PDE to time-order `K - 1` agrees with `compatPoly` to
time-order `K`. -/
lemma sameTimeJet_eq_compatPoly
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    {K : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry f) (x₀, 0))
    (hinit : SameTimeJet 0 f (compatPoly a b_ql u₀ K) x₀)
    (hpde : ∀ k, k < K → SameTimeJet k (parDeriv1 none f) (qlOp a b_ql f) x₀) :
    SameTimeJet K f (compatPoly a b_ql u₀ K) x₀ := by
  have hPK_cd := contDiffAt_compatPoly ha_sm hb_sm hu₀ K 0
  suffices hr : ∀ r ≤ K, SameTimeJet r f (compatPoly a b_ql u₀ K) x₀ from hr K le_rfl
  intro r
  induction r with
  | zero => intro _; exact hinit
  | succ r ih =>
    intro hrK L hL
    by_cases hle : L.count none ≤ r
    · exact ih (by omega) L hle
    · have heq : L.count none = r + 1 := by omega
      have hmem : none ∈ L := List.count_pos_iff.mp (by omega)
      have hperm : L.Perm (L.erase none ++ [none]) :=
        (List.perm_cons_erase hmem).trans (List.perm_append_singleton none (L.erase none)).symm
      have hcnt_e : (L.erase none).count none = r := by
        rw [List.count_erase_self]; omega
      have hK_eq : K = (K - 1) + 1 := by omega
      have hPK_pde : SameTimeJet (K - 1)
          (parDeriv1 none (compatPoly a b_ql u₀ K))
          (qlOp a b_ql (compatPoly a b_ql u₀ K)) x₀ := by
        rw [hK_eq]; exact sameTimeJet_compatPoly_pde ha_sm hb_sm hu₀ (K - 1)
      have hql_eq := sameTimeJet_qlOp ha_sm hb_sm hf hPK_cd (ih (by omega))
      rw [qbPDeriv_perm hperm (hf.of_le (by simp)), qbPDeriv_perm hperm (hPK_cd.of_le (by simp)),
        parDeriv_append, parDeriv_append]
      have hpar1 : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          qbPDeriv [none] g = parDeriv1 none g := fun g ↦ by
        funext x t; simp [parDeriv_cons, qbPDeriv_nil]
      rw [hpar1, hpar1, hpde r (by omega) (L.erase none) (by omega),
        hql_eq (L.erase none) (by omega), hPK_pde (L.erase none) (by omega)]

private lemma parDeriv_spatial_eq_iteratedFDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hv : ContDiffAt ℝ ∞ v x₀)
    {L : List (Option (Fin n))} (hsp : L.count none = 0) :
    qbPDeriv L (fun x _ ↦ v x) x₀ 0 =
      iteratedFDeriv ℝ L.length v x₀
        (fun k ↦ match L[k] with | some i => EuclideanSpace.single i 1 | none => 0) := by
  have hv_st : ContDiffAt ℝ ∞ (uncurry (fun x (_ : ℝ) ↦ v x)) (x₀, 0) :=
    hv.comp (x₀, 0) contDiffAt_fst
  have h1 := iteratedFDeriv_dirVec_eq_parDeriv (hv_st.of_le (by simp))
    (fun k : Fin L.length ↦ L[k])
  have hof : List.ofFn (fun k : Fin L.length ↦ L[k]) = L := List.ofFn_getElem
  rw [hof] at h1
  rw [← h1]
  have hcomp : uncurry (fun x (_ : ℝ) ↦ v x) = v ∘ (ContinuousLinearMap.fst ℝ _ ℝ) := rfl
  rw [hcomp]
  have hf_eq : iteratedFDeriv ℝ L.length (v ∘ (ContinuousLinearMap.fst ℝ _ ℝ)) (x₀, 0) =
      (iteratedFDeriv ℝ L.length v x₀).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.fst ℝ _ ℝ) := by
    have hcd_loc : ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ (L.length : ℕ) v U := by
      obtain ⟨s, hs_nhds, hs_cd⟩ := hv.contDiffOn (m := (L.length : ℕ)) (by simp) (by simp)
      obtain ⟨U, hUs, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hs_nhds
      exact ⟨U, hUopen, hxU, hs_cd.mono hUs⟩
    obtain ⟨U, hUopen, hxU, hUcd⟩ := hcd_loc
    have hpre_open : IsOpen ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) ⁻¹' U) :=
      hUopen.preimage continuous_fst
    let pFst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ
    have hmem : (x₀, (0 : ℝ)) ∈ pFst ⁻¹' U := hxU
    have hw := pFst.iteratedFDerivWithin_comp_right
      hUcd hUopen.uniqueDiffOn hpre_open.uniqueDiffOn (x := (x₀, (0 : ℝ))) hmem (i := L.length)
      le_rfl
    have hp : pFst (x₀, (0 : ℝ)) = x₀ := rfl
    rw [iteratedFDerivWithin_of_isOpen L.length hpre_open hmem, hp,
      iteratedFDerivWithin_of_isOpen L.length hUopen hxU] at hw
    exact hw
  rw [hf_eq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1; funext k
  cases hLk : L[k] with
  | none =>
    exfalso
    have hmem : none ∈ L := hLk ▸ List.getElem_mem k.isLt
    have hpos : 0 < L.count none := List.count_pos_iff.mpr hmem
    omega
  | some i => simp [dirVec_some]

/-- Infinite-order nonlinear parabolic compatibility implies `compatPoly a b_ql u₀ K x t = g x`
for every `x ∈ U_collar ∩ frontier Q` and every `t : ℝ`. -/
theorem compatPoly_eq_g_on_frontier
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_collar ∩ frontier Q) (K : ℕ) (t : ℝ) :
    compatPoly a b_ql u₀ K x t = g x := by
  obtain ⟨w, δ, hδ, hw_sm, hw_init, hw_bdy, hw_pde⟩ :=
    satisfiesNonlinearParabolicCompatibility_iff.mp hcompat
  have hw0 : ContDiffAt ℝ ∞ (uncurry w) (x, 0) := hw_sm x hx 0 ⟨by linarith, hδ⟩
  have hjet_w : ∀ k : ℕ, SameTimeJet k w (compatPoly a b_ql u₀ k) x := by
    intro k
    refine sameTimeJet_eq_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) hw0 ?_ ?_
    · intro L hL
      have hsp : L.count none = 0 := by omega
      have hPK_cd := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) k 0
      rw [← parDeriv_spatial_at_zero hw0 hsp, ← parDeriv_spatial_at_zero hPK_cd hsp]
      have hP0_eq : (fun y (_ : ℝ) ↦ compatPoly a b_ql u₀ k y 0) = fun y _ ↦ u₀ y := by
        ext y _; exact compatPoly_at_zero a b_ql u₀ k y
      have hw0_x : ContDiffAt ℝ ∞ (fun y ↦ w y 0) x :=
        hw0.comp x (contDiffAt_id.prodMk contDiffAt_const)
      rw [hP0_eq, parDeriv_spatial_eq_iteratedFDeriv hw0_x hsp,
        parDeriv_spatial_eq_iteratedFDeriv (hu₀_sm x hx.1) hsp, (hw_init x hx).2 L.length]
    · intro j _ L _
      have hdiff_cd : ContDiffAt ℝ ∞
          (uncurry (fun y s ↦ parDeriv1 none w y s - qlOp a b_ql w y s)) (x, 0) :=
        (contDiffAt_parDeriv1_top hw0 none).sub (contDiffAt_qlOp_top ha_sm hb_sm hw0)
      have hev_diff : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          deriv (w z.1) z.2 -
            ((∑ i, ∑ j, a z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1) i j *
              hessianMatrix (fun y ↦ w y z.2) z.1 i j) +
              b_ql z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1))) =ᶠ[𝓝 (x, 0)]
          uncurry (fun y s ↦ parDeriv1 none w y s - qlOp a b_ql w y s) :=
        ((hw0.of_le (by simp) : ContDiffAt ℝ (1 : ℕ) _ _).eventually (by simp)).mono fun z hz ↦ by
          simp only [uncurry, qlOp_apply, parDeriv1_none_eq_deriv (hz.differentiableAt (by decide))]
      have hzero : qbPDeriv L (fun y s ↦ parDeriv1 none w y s - qlOp a b_ql w y s) x 0 = 0 := by
        have h1 := iteratedFDeriv_dirVec_eq_parDeriv (hdiff_cd.of_le (by simp))
          (fun m : Fin L.length ↦ L[m])
        have hof : List.ofFn (fun m : Fin L.length ↦ L[m]) = L := List.ofFn_getElem
        rw [hof] at h1
        rw [← h1, ← (hev_diff.iteratedFDeriv ℝ L.length).eq_of_nhds, hw_pde x hx L.length]
        simp
      rw [parDeriv_sub L ((contDiffAt_parDeriv1_top hw0 none).of_le (by simp))
        ((contDiffAt_qlOp_top ha_sm hb_sm hw0).of_le (by simp))] at hzero
      linarith
  have hw_dt_zero : ∀ r : ℕ, qbPDeriv (List.replicate (r + 1) none) w x 0 = 0 := by
    intro r
    have hconst : ∀ s ∈ Ioo (-δ) δ, w x s = g x := hw_bdy x hx
    have hiter : ∀ m : ℕ, ∀ s ∈ Ioo (-δ) δ,
        qbPDeriv (List.replicate m none) w x s = iteratedDeriv m (w x) s := by
      intro m
      induction m with
      | zero => intro s _; simp [qbPDeriv_nil, iteratedDeriv_zero]
      | succ m ihm =>
        intro s hs
        rw [List.replicate_succ, parDeriv_cons,
          parDeriv1_none_eq_deriv
            ((contDiffAt_parDeriv_top (hw_sm x hx s hs) (List.replicate m none)).differentiableAt
              (by decide)),
          iteratedDeriv_succ]
        have hev : (fun τ ↦ qbPDeriv (List.replicate m none) w x τ) =ᶠ[𝓝 s]
            iteratedDeriv m (w x) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
          exact ihm τ hτ
        exact hev.deriv_eq
    rw [hiter (r + 1) 0 ⟨by linarith, hδ⟩]
    have hev0 : w x =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ g x := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩)] with
        s hs
      exact hconst s hs
    have hiter0 : iteratedDeriv (r + 1) (w x) 0 = iteratedDeriv (r + 1) (fun _ : ℝ ↦ g x) 0 := by
      simpa only [iteratedDeriv_eq_iteratedFDeriv] using
        congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (hev0.iteratedFDeriv ℝ (r + 1)).eq_of_nhds
    rw [hiter0, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
    simp
  induction K with
  | zero =>
    rw [compatPoly_zero, ← (hw_init x hx).1, hw_bdy x hx 0 ⟨by linarith, hδ⟩]
  | succ k ih =>
    dsimp only [compatPoly]
    rw [ih]
    have hcoeff_zero :
        qbPDeriv (List.replicate k none) (qlOp a b_ql (compatPoly a b_ql u₀ k)) x 0 = 0 := by
      have hPk := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) k 0
      have hPk1 := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) (k + 1) 0
      have h1 := sameTimeJet_qlOp ha_sm hb_sm hPk hPk1
        (sameTimeJet_compatPoly_succ ha_sm hb_sm (hu₀_sm x hx.1) k).symm
        (List.replicate k none) (by simp)
      have h2 := (sameTimeJet_compatPoly_pde ha_sm hb_sm (hu₀_sm x hx.1) k
        (List.replicate k none) (by simp)).symm
      have h3 : qbPDeriv (List.replicate k none)
          (parDeriv1 none (compatPoly a b_ql u₀ (k + 1))) x 0 =
          qbPDeriv (List.replicate (k + 1) none) (compatPoly a b_ql u₀ (k + 1)) x 0 := by
        have happ : List.replicate (k + 1) (none : Option (Fin n)) =
            List.replicate k none ++ [none] := List.replicate_succ'
        rw [happ, parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
      rw [h1, h2, h3, ← hjet_w (k + 1) (List.replicate (k + 1) none) (by simp), hw_dt_zero k]
    rw [hcoeff_zero, mul_zero, add_zero]

/-- Every smooth quasilinear solution `u` on `(U_collar ∩ closure Q) × [0, T]` (`T > 0`) matches
`compatPoly a b_ql u₀ K` to all orders `m ≤ K` at `(x, 0)` for every `x ∈ U_collar ∩ closure Q`. -/
theorem iteratedFDeriv_sub_compatPoly_eq_zero
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_open : IsOpen Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_pde : ∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t)
    (hu_init : ∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) (K : ℕ) :
    ∀ x ∈ U_collar ∩ closure Q, ∀ m ≤ K,
      iteratedFDeriv ℝ m
        (uncurry (fun y t ↦ u y t - compatPoly a b_ql u₀ K y t)) (x, 0) = 0 := by
  have hint : ∀ x ∈ U_collar ∩ Q, ∀ m ≤ K,
      iteratedFDeriv ℝ m
        (uncurry (fun y t ↦ u y t - compatPoly a b_ql u₀ K y t)) (x, 0) = 0 := by
    intro x hx m hm
    have hx_cl : x ∈ U_collar ∩ closure Q := ⟨hx.1, subset_closure hx.2⟩
    have hu0 : ContDiffAt ℝ ∞ (uncurry u) (x, 0) := hu_cd (x, 0) ⟨hx_cl, ⟨le_rfl, hT.le⟩⟩
    have hPK0 : ContDiffAt ℝ ∞ (uncurry (compatPoly a b_ql u₀ K)) (x, 0) :=
      contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) K 0
    have hjet : SameTimeJet K u (compatPoly a b_ql u₀ K) x := by
      refine sameTimeJet_eq_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) hu0 ?_ ?_
      · intro L hL
        have hsp : L.count none = 0 := by omega
        rw [← parDeriv_spatial_at_zero hu0 hsp, ← parDeriv_spatial_at_zero hPK0 hsp]
        have hev_st : uncurry (fun y (_ : ℝ) ↦ u y 0) =ᶠ[𝓝 (x, (0 : ℝ))]
            uncurry (fun y (_ : ℝ) ↦ compatPoly a b_ql u₀ K y 0) := by
          filter_upwards [(continuous_fst.continuousAt.eventually
            ((hU.inter hQ_open).mem_nhds hx))] with w hw
          simp only [uncurry]
          rw [hu_init w.1 ⟨hw.1, subset_closure hw.2⟩, compatPoly_at_zero]
        exact (parDeriv_congr_eventually hev_st L).self_of_nhds
      · intro j _ L _
        have hcont : ContinuousAt
            (uncurry (fun y t ↦ qbPDeriv L (parDeriv1 none u) y t -
              qbPDeriv L (qlOp a b_ql u) y t)) (x, 0) :=
          ((contDiffAt_parDeriv_top (contDiffAt_parDeriv1_top hu0 none) L).sub
            (contDiffAt_parDeriv_top (contDiffAt_qlOp_top ha_sm hb_sm hu0) L)).continuousAt
        have hopen_st : IsOpen ((U_collar ∩ Q) ×ˢ Ioo 0 T) :=
          (hU.inter hQ_open).prod isOpen_Ioo
        have hzero_on : ∀ z ∈ (U_collar ∩ Q) ×ˢ Ioo 0 T,
            qbPDeriv L (parDeriv1 none u) z.1 z.2 - qbPDeriv L (qlOp a b_ql u) z.1 z.2 = 0 := by
          intro z hz
          have hev : uncurry (parDeriv1 none u) =ᶠ[𝓝 z] uncurry (qlOp a b_ql u) := by
            filter_upwards [hopen_st.mem_nhds hz] with w hw
            have hcdw := hu_cd w ⟨⟨hw.1.1, subset_closure hw.1.2⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
            simp only [uncurry, parDeriv1_none_eq_deriv (hcdw.differentiableAt (by decide))]
            exact hu_pde w.1 hw.1 w.2 ⟨hw.2.1, hw.2.2.le⟩
          have hself : qbPDeriv L (parDeriv1 none u) z.1 z.2 =
              qbPDeriv L (qlOp a b_ql u) z.1 z.2 :=
            (parDeriv_congr_eventually hev L).self_of_nhds
          rw [hself, sub_self]
        let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦ (x, T / (k + 2 : ℝ))
        have htend : Tendsto seq atTop (𝓝 (x, (0 : ℝ))) := by
          have h0 : Tendsto (fun k : ℕ ↦ T / (k + 2 : ℝ)) atTop (𝓝 0) :=
            (tendsto_const_nhds (x := T)).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
          exact tendsto_const_nhds.prodMk_nhds h0
        have hseq_zero : ∀ k : ℕ, uncurry (fun y t ↦ qbPDeriv L (parDeriv1 none u) y t -
            qbPDeriv L (qlOp a b_ql u) y t) (seq k) = 0 := fun k ↦ by
          refine hzero_on (seq k) ⟨hx, ?_, ?_⟩
          · positivity
          · have hk2 : (1 : ℝ) < (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
            exact div_lt_self hT hk2
        have hlim : qbPDeriv L (parDeriv1 none u) x 0 - qbPDeriv L (qlOp a b_ql u) x 0 = 0 :=
          tendsto_nhds_unique (hcont.tendsto.comp htend)
            ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hseq_zero k).symm)
        linarith
    have hdiff_cd : ContDiffAt ℝ ∞
        (uncurry (fun y t ↦ u y t - compatPoly a b_ql u₀ K y t)) (x, 0) := hu0.sub hPK0
    ext w
    have hw : w = fun k ↦ ∑ d : Option (Fin n), dirCoeff (w k) d • dirVec d := by
      funext k; exact dirVec_sum_decomp (w k)
    rw [hw, ContinuousMultilinearMap.map_sum, zero_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
      iteratedFDeriv_dirVec_eq_parDeriv (hdiff_cd.of_le (by simp)) σ,
      parDeriv_sub (List.ofFn σ) (hu0.of_le (by simp)) (hPK0.of_le (by simp))]
    have hcnt : (List.ofFn σ).count none ≤ K :=
      (List.count_le_length).trans (by rw [List.length_ofFn]; exact hm)
    rw [hjet (List.ofFn σ) hcnt, sub_self, mul_zero]
  intro x hx m hm
  have hdiff_cd : ContDiffAt ℝ ∞
      (uncurry (fun y t ↦ u y t - compatPoly a b_ql u₀ K y t)) (x, 0) :=
    (hu_cd (x, 0) ⟨hx, ⟨le_rfl, hT.le⟩⟩).sub (contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm x hx.1) K 0)
  have hcont : ContinuousAt
      (iteratedFDeriv ℝ m (uncurry (fun y t ↦ u y t - compatPoly a b_ql u₀ K y t))) (x, 0) :=
    (hdiff_cd.iteratedFDeriv_right (m := 0) (i := m) (by simp)).continuousAt
  have hx_cl : x ∈ closure (U_collar ∩ Q) := by
    rw [_root_.mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, hyO, hyQ⟩ := _root_.mem_closure_iff.mp hx.2 (O ∩ U_collar) (hO.inter hU) ⟨hxO, hx.1⟩
    exact ⟨y, hyO.1, hyO.2, hyQ⟩
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hx_cl
  have htend : Tendsto (fun k ↦ (seq k, (0 : ℝ))) atTop (𝓝 (x, (0 : ℝ))) :=
    hseq_tend.prodMk_nhds tendsto_const_nhds
  exact tendsto_nhds_unique (hcont.tendsto.comp htend)
    ((tendsto_const_nhds (x := 0)).congr fun k ↦ (hint (seq k) (hseq_mem k) m hm).symm)

/-- Smooth forcing `F_K(x, t)` vanishing for `t ≥ 0` and equal to `∂_t P_K - qlOp(P_K)` for
`t < 0`, independent of any particular solution `u` or horizon `T`. -/
@[expose] def compatForcing
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if 0 ≤ t then 0
  else parDeriv1 none (compatPoly a b_ql u₀ K) x t - qlOp a b_ql (compatPoly a b_ql u₀ K) x t

@[simp] lemma compatForcing_nonneg
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    compatForcing a b_ql u₀ K x t = 0 := by
  simp only [compatForcing, ht, ↓reduceIte]

lemma compatForcing_neg
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t < 0) :
    compatForcing a b_ql u₀ K x t =
      parDeriv1 none (compatPoly a b_ql u₀ K) x t - qlOp a b_ql (compatPoly a b_ql u₀ K) x t := by
  simp only [compatForcing, not_le.mpr ht, ↓reduceIte]

/-- For `K ≥ 1`, `compatForcing a b_ql u₀ K` is `ContDiffOn ℝ (K - 1)` on `U_collar × ℝ`. -/
theorem contDiffOn_compatForcing
    {U_collar : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_collar)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x) {K : ℕ} (hK : 1 ≤ K) :
    ContDiffOn ℝ (K - 1 : ℕ) (uncurry (compatForcing a b_ql u₀ K)) (U_collar ×ˢ Set.univ) := by
  let g_neg : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    uncurry (fun x t ↦ parDeriv1 none (compatPoly a b_ql u₀ K) x t -
      qlOp a b_ql (compatPoly a b_ql u₀ K) x t)
  have hg_cd : ContDiffOn ℝ (K - 1 : ℕ) g_neg (U_collar ×ˢ Set.univ) := by
    intro z hz
    have hP := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm z.1 hz.1) K z.2
    exact (((contDiffAt_parDeriv1_top hP none).sub
      (contDiffAt_qlOp_top ha_sm hb_sm hP)).of_le (by simp)).contDiffWithinAt
  have h0_cd : ContDiffOn ℝ (K - 1 : ℕ) (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ (0 : ℝ))
      (U_collar ×ˢ Set.univ) := contDiffOn_const
  let ℓ_t : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
  refine contDiffOn_if_hyperplane (hU.prod isOpen_univ) ℓ_t h0_cd hg_cd ?_
  intro m hm z hz hℓ
  have htz : z.2 = 0 := hℓ
  have hzeq : z = (z.1, 0) := Prod.ext rfl htz
  rw [hzeq]
  have hzero_c : iteratedFDeriv ℝ m (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ (0 : ℝ)) (z.1, 0) = 0 :=
    match m with
    | 0 => by ext; simp
    | m + 1 => by rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; rfl
  rw [hzero_c]
  have hP0 := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm z.1 hz.1) K 0
  have hdt0 := contDiffAt_parDeriv1_top hP0 none
  have hql0 := contDiffAt_qlOp_top ha_sm hb_sm hP0
  have hg0 : ContDiffAt ℝ ∞ g_neg (z.1, 0) := hdt0.sub hql0
  symm
  ext w
  have hw : w = fun k ↦ ∑ d : Option (Fin n), dirCoeff (w k) d • dirVec d := by
    funext k; exact dirVec_sum_decomp (w k)
  rw [hw, ContinuousMultilinearMap.map_sum, zero_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  change (∏ i, dirCoeff (w i) (σ i)) * iteratedFDeriv ℝ m g_neg (z.1, 0)
    (fun k ↦ dirVec (σ k)) = 0
  rw [iteratedFDeriv_dirVec_eq_parDeriv (hg0.of_le (by simp)) σ,
    parDeriv_sub (List.ofFn σ) (hdt0.of_le (by simp)) (hql0.of_le (by simp))]
  have hK_eq : K = (K - 1) + 1 := by omega
  have hpde : SameTimeJet (K - 1)
      (parDeriv1 none (compatPoly a b_ql u₀ K))
      (qlOp a b_ql (compatPoly a b_ql u₀ K)) z.1 := by
    rw [hK_eq]; exact sameTimeJet_compatPoly_pde ha_sm hb_sm (hu₀_sm z.1 hz.1) (K - 1)
  have hcnt : (List.ofFn σ).count none ≤ K - 1 :=
    (List.count_le_length).trans (by rw [List.length_ofFn]; exact hm)
  rw [hpde (List.ofFn σ) hcnt, sub_self, mul_zero]

/-- **Interior backward-in-time `C^K` extension**: given a collar solution `u` on
`(U_collar ∩ closure Q) × [0, T]` (`T > 0`), gluing `u` (`t ≥ 0`) with `compatPoly a b_ql u₀ K`
(`t < 0`) is `ContDiffAt ℝ K` at every point of `(U_collar ∩ Q) × Iic T` and solves the quasilinear
PDE with forcing `compatForcing a b_ql u₀ K` on `(U_collar ∩ Q) × Iic T`. -/
theorem interior_backward_extension
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_open : IsOpen Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_pde : ∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t)
    (hu_init : ∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) {K : ℕ} (hK : 2 ≤ K) :
    let u_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t
    (∀ z ∈ (U_collar ∩ Q) ×ˢ Iic T, ContDiffAt ℝ K (uncurry u_ext) z) ∧
    (∀ x ∈ U_collar ∩ Q, ∀ t ≤ T,
      deriv (u_ext x) t = qlOp a b_ql u_ext x t + compatForcing a b_ql u₀ K x t) := by
  intro u_ext
  have hmatch := iteratedFDeriv_sub_compatPoly_eq_zero hQ_open hU ha_sm hb_sm hu₀_sm hT
    hu_cd hu_pde hu_init K
  have hcd : ∀ z ∈ (U_collar ∩ Q) ×ˢ Iic T, ContDiffAt ℝ K (uncurry u_ext) z := by
    intro z hz
    rcases lt_trichotomy z.2 0 with hlt | heq | hgt
    · have hPK := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm z.1 hz.1.1) K z.2
      have hev : uncurry u_ext =ᶠ[𝓝 z] uncurry (compatPoly a b_ql u₀ K) := by
        filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds hlt)] with w hw
        simp only [uncurry, u_ext, not_le.mpr (mem_Iio.mp hw), ↓reduceIte]
      exact (hPK.of_le (by simp)).congr_of_eventuallyEq hev
    · have hu0 := hu_cd (z.1, 0) ⟨⟨hz.1.1, subset_closure hz.1.2⟩, ⟨le_rfl, hT.le⟩⟩
      obtain ⟨s, hs_nhds, hs_cd⟩ := hu0.contDiffOn (m := (K : ℕ)) (by simp) (by simp)
      obtain ⟨O₁, hO₁s, hO₁_open, hzO₁⟩ := _root_.mem_nhds_iff.mp hs_nhds
      let O := O₁ ∩ ((U_collar ∩ Q) ×ˢ Set.univ)
      have hO_open : IsOpen O := hO₁_open.inter ((hU.inter hQ_open).prod isOpen_univ)
      have hzO : z ∈ O := by
        have hzeq : z = (z.1, 0) := Prod.ext rfl heq
        rw [hzeq]; exact ⟨hzO₁, ⟨hz.1, mem_univ _⟩⟩
      have hfO : ContDiffOn ℝ K (uncurry u) O :=
        hs_cd.mono (inter_subset_left.trans hO₁s)
      have hgO : ContDiffOn ℝ K (uncurry (compatPoly a b_ql u₀ K)) O := fun w hw ↦
        ((contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm w.1 hw.2.1.1) K w.2).of_le
          (by simp)).contDiffWithinAt
      let ℓ_t : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
      have hgl : ContDiffOn ℝ K (uncurry u_ext) O :=
        contDiffOn_if_hyperplane hO_open ℓ_t hfO hgO fun m hm w hw hℓ ↦ by
          have hw0 : w = (w.1, 0) := Prod.ext rfl hℓ
          rw [hw0]
          have hsub0 := hmatch w.1 ⟨hw.2.1.1, subset_closure hw.2.1.2⟩ m hm
          have huw : ContDiffAt ℝ (m : ℕ) (uncurry u) w :=
            (hfO.contDiffAt (hO_open.mem_nhds hw)).of_le (by exact_mod_cast hm)
          have hgw : ContDiffAt ℝ (m : ℕ) (uncurry (compatPoly a b_ql u₀ K)) w :=
            (hgO.contDiffAt (hO_open.mem_nhds hw)).of_le (by exact_mod_cast hm)
          rw [hw0] at huw hgw
          have hsub_eq : iteratedFDeriv ℝ m
              (uncurry (fun y t ↦ u y t - compatPoly a b_ql u₀ K y t)) (w.1, 0) =
              iteratedFDeriv ℝ m (uncurry u) (w.1, 0) -
                iteratedFDeriv ℝ m (uncurry (compatPoly a b_ql u₀ K)) (w.1, 0) :=
            iteratedFDeriv_sub_apply huw hgw
          exact sub_eq_zero.mp (hsub_eq.symm.trans hsub0)
      exact hgl.contDiffAt (hO_open.mem_nhds hzO)
    · have huz := hu_cd z ⟨⟨hz.1.1, subset_closure hz.1.2⟩, ⟨hgt.le, hz.2⟩⟩
      have hev : uncurry u_ext =ᶠ[𝓝 z] uncurry u := by
        filter_upwards [continuous_snd.continuousAt.eventually (Ioi_mem_nhds hgt)] with w hw
        simp only [uncurry, u_ext, (mem_Ioi.mp hw).le, ↓reduceIte]
      exact (huz.of_le (by simp)).congr_of_eventuallyEq hev
  refine ⟨hcd, fun x hx t ht ↦ ?_⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : uncurry u_ext =ᶠ[𝓝 (x, t)] uncurry (compatPoly a b_ql u₀ K) := by
      filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds hlt)] with w hw
      simp only [uncurry, u_ext, not_le.mpr (mem_Iio.mp hw), ↓reduceIte]
    have hdt : deriv (u_ext x) t = parDeriv1 none (compatPoly a b_ql u₀ K) x t := by
      rw [← parDeriv1_none_eq_deriv ((hcd (x, t) ⟨hx, ht⟩).differentiableAt (by
        have : (2 : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hK
        intro h0; rw [h0] at this; exact absurd this (by decide)))]
      exact parDeriv1_congr_eventually hev none
    have hql : qlOp a b_ql u_ext x t = qlOp a b_ql (compatPoly a b_ql u₀ K) x t := by
      simp only [qlOp_apply, u_ext, not_le.mpr hlt, ↓reduceIte]
    rw [hdt, hql, compatForcing_neg a b_ql u₀ K x hlt]
    ring
  · have hdt_cd : ContDiffAt ℝ (K : ℕ) (uncurry u_ext) (x, 0) := hcd (x, 0) ⟨hx, hT.le⟩
    have hdt_c : ContinuousAt (fun s ↦ deriv (u_ext x) s) 0 := by
      have hev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u_ext w.1) w.2) =ᶠ[𝓝 (x, 0)]
          uncurry (parDeriv1 none u_ext) :=
        (hdt_cd.eventually (by simp)).mono fun w hw ↦
          (parDeriv1_none_eq_deriv (hw.differentiableAt (by
            have : (2 : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hK
            intro h0; rw [h0] at this; exact absurd this (by decide)))).symm
      have hcd1 : ContDiffAt ℝ 1 (uncurry (parDeriv1 none u_ext)) (x, 0) := by
        have hle : ((1 : WithTop ℕ∞) + 1) ≤ (K : WithTop ℕ∞) := by
          have : ((1 : WithTop ℕ∞) + 1) = ((2 : ℕ) : WithTop ℕ∞) := by decide
          rw [this]; exact_mod_cast hK
        exact contDiffAt_parDeriv1 (hdt_cd.of_le hle) none
      exact (hcd1.continuousAt.congr hev.symm).comp (continuousAt_const.prodMk continuousAt_id)
    have hql_c : ContinuousAt (fun s ↦ qlOp a b_ql u_ext x s) 0 := by
      have hcd2 : ContDiffAt ℝ (2 : ℕ) (uncurry u_ext) (x, 0) :=
        hdt_cd.of_le (by exact_mod_cast hK)
      have hcont_st : ContinuousAt (uncurry (qlOp a b_ql u_ext)) (x, 0) := by
        have hsum_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
            ∑ i, ∑ j, a w.1 (u_ext w.1 w.2) (gradient (fun y ↦ u_ext y w.2) w.1) i j *
              hessianMatrix (fun y ↦ u_ext y w.2) w.1 i j) (x, 0) := by
          refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
          have ha_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              a w.1 (u_ext w.1 w.2) (gradient (fun y ↦ u_ext y w.2) w.1) i j) (x, 0) :=
            (contDiffAt_comp_parJet_nat (k := 0) (ha_sm i j)
              (hcd2.of_le (by decide))).continuousAt
          have hd2_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              hessianMatrix (fun y ↦ u_ext y w.2) w.1 i j) (x, 0) := by
            have hev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
                hessianMatrix (fun y ↦ u_ext y w.2) w.1 i j) =ᶠ[𝓝 (x, 0)]
                uncurry (qbPDeriv [some i, some j] u_ext) :=
              (hcd2.eventually (by simp)).mono fun w hw ↦
                (parDeriv_some_some_eq_hessian hw i j).symm
            exact (contDiffAt_parDeriv_nat (k := 0) [some i, some j] hcd2).continuousAt.congr
              hev.symm
          exact Filter.Tendsto.mul ha_c hd2_c
        have hb_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
            b_ql w.1 (u_ext w.1 w.2) (gradient (fun y ↦ u_ext y w.2) w.1)) (x, 0) :=
          (contDiffAt_comp_parJet_nat (k := 0) hb_sm (hcd2.of_le (by decide))).continuousAt
        exact Filter.Tendsto.add hsum_c hb_c
      exact hcont_st.comp (continuousAt_const.prodMk continuousAt_id)
    let seq : ℕ → ℝ := fun k ↦ T / (k + 2 : ℝ)
    have htend : Tendsto seq atTop (𝓝 0) :=
      (tendsto_const_nhds (x := T)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have heq_seq : ∀ k : ℕ, deriv (u_ext x) (seq k) = qlOp a b_ql u_ext x (seq k) := by
      intro k
      have hk_pos : 0 < seq k := by dsimp only [seq]; positivity
      have hk_le : seq k ≤ T := by
        dsimp only [seq]
        have hk2 : (1 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_le_self hT.le hk2
      have hev_t : u_ext x =ᶠ[𝓝 (seq k)] u x := by
        filter_upwards [isOpen_Ioi.mem_nhds (show seq k ∈ Ioi (0 : ℝ) from hk_pos)] with s hs
        simp only [u_ext, (mem_Ioi.mp hs).le, ↓reduceIte]
      rw [hev_t.deriv_eq, hu_pde x hx (seq k) ⟨hk_pos, hk_le⟩]
      simp only [qlOp_apply, u_ext, hk_pos.le, ↓reduceIte]
    rw [compatForcing_nonneg a b_ql u₀ K x le_rfl, add_zero]
    exact tendsto_nhds_unique (hdt_c.tendsto.comp htend)
      ((hql_c.tendsto.comp htend).congr fun k ↦ (heq_seq k).symm)
  · have hev_t : u_ext x =ᶠ[𝓝 t] u x := by
      filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from hgt)] with s hs
      simp only [u_ext, (mem_Ioi.mp hs).le, ↓reduceIte]
    rw [hev_t.deriv_eq, hu_pde x hx t ⟨hgt, ht⟩, compatForcing_nonneg a b_ql u₀ K x hgt.le,
      add_zero]
    simp only [qlOp_apply, u_ext, hgt.le, ↓reduceIte]

end CompatibilityPolynomial

end TauCeti.PDE
