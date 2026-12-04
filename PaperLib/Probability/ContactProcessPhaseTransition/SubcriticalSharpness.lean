module

public import PaperLib.Probability.ContactProcessPhaseTransition.DiscreteSharpness
public import PaperLib.Probability.ContactProcessPhaseTransition.TreeCover

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Regular-Tree Renewal Contraction and Uniform Subcritical Mass Decay

This module combines discrete Duminil-Copin–Tassion sharpness (`DiscreteSharpness.lean`) with
regular-tree geometry and universal-covering coupling (`TreeCover.lean`) to prove uniform
exponential single-site mass contraction below $\lambda_c^{(1)}(\mathbb{T}^{k+1})$:

1. **Renewal contraction on regular trees**: `ProbabilityTheory.boundaryError` and
   `ProbabilityTheory.treeDiscreteMass_le_of_discretePhi_le`.
2. **Logistic Trotter–Lie asymptotics**: first-order convergence of exponential discretizations
   and their logistic parameter trajectories.
3. **Uniform subcritical mass contraction**:
   `ProbabilityTheory.exists_time_infectedMass_le_half_regularTree`.

## Main declarations

* `ProbabilityTheory.boundaryError`, `ProbabilityTheory.treeDiscreteMass_le_of_discretePhi_le`.
* `ProbabilityTheory.exists_time_infectedMass_le_half_regularTree`.
-/

@[expose] public section

noncomputable section

open Finset Filter SimpleGraph
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Renewal contraction on regular trees -/

section RenewalContraction

/-- Uniform spatial-boundary error incurred when truncating a box of spatial radius `N` and time
horizon `M` inside the `(k + 1)`-regular tree. -/
def boundaryError (k N M : ℕ) (p : ℝ) : ℝ :=
  (k + 1 : ℝ) * p * (M : ℝ) * Real.exp (-(N : ℝ)) * (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M

/-- Definitional formula for `boundaryError`. -/
theorem boundaryError_def (k N M : ℕ) (p : ℝ) :
    boundaryError k N M p =
      (k + 1 : ℝ) * p * (M : ℝ) * Real.exp (-(N : ℝ)) *
        (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M := rfl

private theorem exists_first_exit_outerBdy {V : Type*} [Fintype V] (G : SimpleGraph V)
    {K : ℕ} (hK : 0 < K) (S : Finset (V × Fin K)) (ω : Fin K × StepEdge V → Bool)
    {u y : V} (hu : (u, ⟨0, hK⟩) ∈ S) (hp : HasDiscretePath G ω 0 u K y) :
    ∃ e ∈ outerBdy G K S,
      HasDiscretePathIn G ω S 0 u e.1.val (edgeSrc e.2) ∧
        ω e = true ∧ HasDiscretePath G ω (e.1.val + 1) (edgeDst e.2) K y := by
  have hrec : ∀ {k j : ℕ} {v z : V}, HasDiscretePath G ω k v j z → j = K →
      ∀ (hk : k < K), (v, ⟨k, hk⟩) ∈ S →
      ∃ e ∈ outerBdy G K S,
        HasDiscretePathIn G ω S k v e.1.val (edgeSrc e.2) ∧
          ω e = true ∧ HasDiscretePath G ω (e.1.val + 1) (edgeDst e.2) K z := by
    intro k j v z h
    induction h with
    | refl r _ _ => intro hj hr _; omega
    | @stepVert r j' hr v' z' hopen hrest ih =>
      intro hj _ hvS
      let e : Fin K × StepEdge V := (⟨r, hr⟩, .inl v')
      by_cases hint : isInteriorEdge S e
      · obtain ⟨hnext, _, hdstS⟩ := (isInteriorEdge_iff_src_dst S e).mp hint
        obtain ⟨e', he', hpin, ho', ht'⟩ := ih hj hnext hdstS
        exact ⟨e', he', .stepVert hr hvS hopen hpin, ho', ht'⟩
      · exact ⟨e, (mem_outerBdy G K S e).mpr ⟨trivial, hvS, hint⟩,
          .refl r hr v' hvS, hopen, hj ▸ hrest⟩
    | @stepDiag r j' hr v' w' z' hadj hopen hrest ih =>
      intro hj _ hvS
      let e : Fin K × StepEdge V := (⟨r, hr⟩, .inr (v', w'))
      by_cases hint : isInteriorEdge S e
      · obtain ⟨hnext, _, hdstS⟩ := (isInteriorEdge_iff_src_dst S e).mp hint
        obtain ⟨e', he', hpin, ho', ht'⟩ := ih hj hnext hdstS
        exact ⟨e', he', .stepDiag hr hvS hadj hopen hpin, ho', ht'⟩
      · exact ⟨e, (mem_outerBdy G K S e).mpr ⟨hadj, hvS, hint⟩,
          .refl r hr v' hvS, hopen, hj ▸ hrest⟩
  exact hrec hp rfl hK hu

/-- **Renewal exponential decay on the `(k + 1)`-regular tree**: if there exists a space-time box
`S ∋ (treeBallRoot k N, 0)` with `discretePhi ... S + boundaryError k N M p ≤ θ ≤ 1`, then
`treeDiscreteMass k p q m ≤ (1 + (k + 1) * p) ^ M * θ ^ (m / M)` for all `m : ℕ`. -/
theorem treeDiscreteMass_le_of_discretePhi_le (k N M : ℕ) (hM : 0 < M)
    {p q θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {S : Finset (↥(treeBall k N) × Fin M)}
    (hroot : (treeBallRoot k N, ⟨0, hM⟩) ∈ S)
    (hphi : discretePhi (treeBallGraph k N) M (treeBallRoot k N) p q S +
      boundaryError k N M p ≤ θ) (m : ℕ) :
    treeDiscreteMass k p q m ≤ (1 + (k + 1 : ℝ) * p) ^ M * θ ^ (m / M) := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < M
    · rw [Nat.div_eq_of_lt hm, pow_zero, mul_one]
      exact (treeDiscreteMass_le_pow k hp0 hp1 hq0 hq1 m).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hm.le)
    · push Not at hm
      have hm_pos : 0 < m := lt_of_lt_of_le hM hm
      let R : ℕ := N + m
      let G_R := treeBallGraph k R
      let o_R := treeBallRoot k R
      let G_N := treeBallGraph k N
      let o_N := treeBallRoot k N
      let π_R := stParam G_R m p q
      let π_N := stParam G_N M p q
      have hπ_R := stParam_mem_Icc G_R m hp0 hp1 hq0 hq1
      have hπ_N := stParam_mem_Icc G_N M hp0 hp1 hq0 hq1
      let ιV : ↥(treeBall k N) → ↥(treeBall k R) := fun x ↦
        ⟨x.1, mem_treeBall.mpr (by have := mem_treeBall.mp x.2; omega)⟩
      have hιV_inj : Function.Injective ιV := fun x y h ↦
        Subtype.ext (congrArg (Subtype.val : ↥(treeBall k R) → RegularTreeBranch k) h)
      have hιV_root : ιV o_N = o_R := rfl
      have hιV_adj (x y : ↥(treeBall k N)) : G_R.Adj (ιV x) (ιV y) ↔ G_N.Adj x y := Iff.rfl
      let ιST : ↥(treeBall k N) × Fin M → ↥(treeBall k R) × Fin m :=
        fun x ↦ (ιV x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt hm⟩)
      let S_R : Finset (↥(treeBall k R) × Fin m) := S.image ιST
      have hroot_R : (o_R, ⟨0, hm_pos⟩) ∈ S_R :=
        Finset.mem_image.mpr ⟨(o_N, ⟨0, hM⟩), hroot, rfl⟩
      let ιE : Fin M × StepEdge ↥(treeBall k N) → Fin m × StepEdge ↥(treeBall k R) :=
        fun e ↦ (⟨e.1.val, lt_of_lt_of_le e.1.isLt hm⟩, match e.2 with
          | .inl x => .inl (ιV x)
          | .inr (x, y) => .inr (ιV x, ιV y))
      have hιE_inj : Function.Injective ιE := by
        rintro ⟨t₁, e₁⟩ ⟨t₂, e₂⟩ h
        simp only [ιE, Prod.mk.injEq, Fin.ext_iff] at h
        have ht : t₁ = t₂ := Fin.ext h.1
        subst ht
        refine Prod.ext rfl ?_
        rcases e₁ with x₁ | ⟨x₁, y₁⟩ <;> rcases e₂ with x₂ | ⟨x₂, y₂⟩
        · exact congrArg Sum.inl (hιV_inj (Sum.inl.inj h.2))
        · cases h.2
        · cases h.2
        · have hp := Sum.inr.inj h.2
          exact congrArg Sum.inr
            (Prod.ext (hιV_inj (congrArg Prod.fst hp)) (hιV_inj (congrArg Prod.snd hp)))
      have hιE_param (e : Fin M × StepEdge ↥(treeBall k N)) :
          π_N e = π_R (ιE e) := by
        rcases e with ⟨t, x | ⟨x, y⟩⟩
        · rfl
        · dsimp only [π_N, π_R, ιE]
          rw [stParam_apply, stParam_apply]
          by_cases hadj : G_N.Adj x y
          · rw [stepParam_inr_of_adj hadj, stepParam_inr_of_adj ((hιV_adj x y).mpr hadj)]
          · rw [stepParam_inr_of_not_adj hadj,
              stepParam_inr_of_not_adj (mt (hιV_adj x y).mp hadj)]
      let P_in (e : Fin m × StepEdge ↥(treeBall k R)) : ℝ :=
        bernProb π_R (fun ω ↦ HasDiscretePathIn G_R ω S_R 0 o_R e.1.val (edgeSrc e.2))
      have hP_in_nn (e : Fin m × StepEdge ↥(treeBall k R)) : 0 ≤ P_in e :=
        bernProb_nonneg hπ_R _
      have hpathIn_iff (ω : Fin m × StepEdge ↥(treeBall k R) → Bool)
          {a b : ℕ} {u v : ↥(treeBall k N)} :
          HasDiscretePathIn G_R ω S_R a (ιV u) b (ιV v) ↔
            HasDiscretePathIn G_N (ω ∘ ιE) S a u b v := by
        constructor
        · intro hp
          have hgen : ∀ {a' b' : ℕ} {x' y' : ↥(treeBall k R)},
              HasDiscretePathIn G_R ω S_R a' x' b' y' →
              ∀ (u' v' : ↥(treeBall k N)), x' = ιV u' → y' = ιV v' →
              HasDiscretePathIn G_N (ω ∘ ιE) S a' u' b' v' := by
            intro a' b' x' y' h
            induction h with
            | refl r hr z hz =>
              intro u' v' hx hy
              subst hx
              have huv : u' = v' := hιV_inj hy
              subst huv
              obtain ⟨⟨w, tw⟩, hwS, hweq⟩ := Finset.mem_image.mp hz
              simp only [ιST, Prod.mk.injEq, Fin.ext_iff] at hweq
              have hwu : w = u' := hιV_inj hweq.1
              have htr : r < M := hweq.2 ▸ tw.isLt
              have htw : tw = ⟨r, htr⟩ := Fin.ext hweq.2
              subst hwu; subst htw
              exact .refl r htr w hwS
            | @stepVert r b'' hr x'' y'' hxS hopen hrest ih =>
              intro u' v' hx hy
              subst hx
              obtain ⟨⟨w, tw⟩, hwS, hweq⟩ := Finset.mem_image.mp hxS
              simp only [ιST, Prod.mk.injEq, Fin.ext_iff] at hweq
              have hwu : w = u' := hιV_inj hweq.1
              have htr : r < M := hweq.2 ▸ tw.isLt
              have htw : tw = ⟨r, htr⟩ := Fin.ext hweq.2
              subst hwu; subst htw
              exact .stepVert htr hwS hopen (ih w v' rfl hy)
            | @stepDiag r b'' hr x'' z'' y'' hxS hadj hopen hrest ih =>
              intro u' v' hx hy
              subst hx
              obtain ⟨⟨w, tw⟩, hwS, hweq⟩ := Finset.mem_image.mp hxS
              simp only [ιST, Prod.mk.injEq, Fin.ext_iff] at hweq
              have hwu : w = u' := hιV_inj hweq.1
              have htr : r < M := hweq.2 ▸ tw.isLt
              have htw : tw = ⟨r, htr⟩ := Fin.ext hweq.2
              subst hwu; subst htw
              obtain ⟨hn, hzS⟩ := hrest.start_mem
              obtain ⟨⟨z₀, tz⟩, _, hzeq⟩ := Finset.mem_image.mp hzS
              simp only [ιST, Prod.mk.injEq] at hzeq
              have hz_eq : z'' = ιV z₀ := hzeq.1.symm
              subst hz_eq
              exact .stepDiag htr hwS ((hιV_adj w z₀).mp hadj) hopen (ih z₀ v' rfl hy)
          exact hgen hp u v rfl rfl
        · intro hp
          induction hp with
          | refl r hr z hz =>
            exact .refl r (lt_of_lt_of_le hr hm) (ιV z)
              (Finset.mem_image.mpr ⟨(z, ⟨r, hr⟩), hz, rfl⟩)
          | stepVert hr hu hopen _ ih =>
            exact .stepVert (lt_of_lt_of_le hr hm)
              (Finset.mem_image.mpr ⟨(_, ⟨_, hr⟩), hu, rfl⟩) hopen ih
          | stepDiag hr hu hadj hopen _ ih =>
            exact .stepDiag (lt_of_lt_of_le hr hm)
              (Finset.mem_image.mpr ⟨(_, ⟨_, hr⟩), hu, rfl⟩)
              ((hιV_adj _ _).mpr hadj) hopen ih
      have hmass_eq : treeDiscreteMass k p q m =
          ∑ y : ↥(treeBall k R),
            bernProb π_R (fun ω ↦ HasDiscretePath G_R ω 0 o_R m y) := by
        have hsh := sum_hasDiscretePath_treeBall_shift k R m 0 m (Nat.zero_le m) le_rfl p q o_R
          (by simp [o_R, R])
        simpa [G_R, o_R, π_R] using hsh.symm
      have hy_le (y : ↥(treeBall k R)) :
          bernProb π_R (fun ω ↦ HasDiscretePath G_R ω 0 o_R m y) ≤
            ∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e *
              bernProb π_R (fun ω ↦
                HasDiscretePath G_R ω (e.1.val + 1) (edgeDst e.2) m y) := by
        have hsub : bernProb π_R (fun ω ↦ HasDiscretePath G_R ω 0 o_R m y) ≤
            bernProb π_R (fun ω ↦ ∃ e ∈ outerBdy G_R m S_R,
              HasDiscretePathIn G_R ω S_R 0 o_R e.1.val (edgeSrc e.2) ∧
              ω e = true ∧ HasDiscretePath G_R ω (e.1.val + 1) (edgeDst e.2) m y) :=
          bernProb_mono_pred hπ_R fun ω hp ↦
            exists_first_exit_outerBdy G_R hm_pos S_R ω hroot_R hp
        refine hsub.trans ((bernProb_finset_exists_le_sum (outerBdy G_R m S_R) hπ_R _).trans_eq ?_)
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hfac1 := bernProb_and_of_disjoint π_R
          (fun e' : Fin m × StepEdge ↥(treeBall k R) ↦ e'.1.val < e.1.val)
          (A := fun ω ↦ HasDiscretePathIn G_R ω S_R 0 o_R e.1.val (edgeSrc e.2))
          (B := fun ω ↦ ω e = true ∧
            HasDiscretePath G_R ω (e.1.val + 1) (edgeDst e.2) m y)
          (fun _ _ h ↦ hasDiscretePathIn_congr_lt h le_rfl)
          (fun ω₁ ω₂ h ↦ by
            have heq : ω₁ e = ω₂ e := h e (Nat.lt_irrefl _)
            have hge : ∀ f : Fin m × StepEdge ↥(treeBall k R), e.1.val + 1 ≤ f.1.val →
                ω₁ f = ω₂ f := fun f hf ↦ h f (by omega)
            rw [heq, hasDiscretePath_congr_ge hge le_rfl])
        have hfac2 := bernProb_and_of_disjoint π_R
          (fun e' : Fin m × StepEdge ↥(treeBall k R) ↦ e' = e)
          (A := fun ω ↦ ω e = true)
          (B := fun ω ↦ HasDiscretePath G_R ω (e.1.val + 1) (edgeDst e.2) m y)
          (fun ω₁ ω₂ h ↦ by rw [h e rfl])
          (fun ω₁ ω₂ h ↦ hasDiscretePath_congr_ge (fun f hf ↦ h f fun hfe ↦ by
            have := congrArg (fun x : Fin m × StepEdge ↥(treeBall k R) ↦ x.1.val) hfe
            omega) le_rfl)
        dsimp only [P_in]
        rw [hfac1, hfac2, bernProb_eval_eq_param]
        ring
      have hsrc_mem (e : Fin m × StepEdge ↥(treeBall k R)) (he : e ∈ outerBdy G_R m S_R) :
          ∃ (u₀ : ↥(treeBall k N)) (t₀ : Fin M),
            (u₀, t₀) ∈ S ∧ ιV u₀ = edgeSrc e.2 ∧ t₀.val = e.1.val := by
        have hmem_src := ((mem_outerBdy G_R m S_R e).mp he).2.1
        obtain ⟨⟨u₀, t₀⟩, hmem, heq⟩ := Finset.mem_image.mp hmem_src
        simp only [ιST, Prod.mk.injEq, Fin.ext_iff] at heq
        exact ⟨u₀, t₀, hmem, heq.1, heq.2⟩
      have hstep_sum : treeDiscreteMass k p q m ≤
          (∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e) *
            ((1 + (k + 1 : ℝ) * p) ^ M * θ ^ ((m - M) / M)) := by
        rw [hmass_eq]
        calc ∑ y : ↥(treeBall k R), bernProb π_R (fun ω ↦ HasDiscretePath G_R ω 0 o_R m y)
            ≤ ∑ y : ↥(treeBall k R), ∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e *
                bernProb π_R (fun ω ↦
                  HasDiscretePath G_R ω (e.1.val + 1) (edgeDst e.2) m y) :=
              Finset.sum_le_sum fun y _ ↦ hy_le y
          _ = ∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e *
                ∑ y : ↥(treeBall k R),
                  bernProb π_R (fun ω ↦
                    HasDiscretePath G_R ω (e.1.val + 1) (edgeDst e.2) m y) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e *
                ((1 + (k + 1 : ℝ) * p) ^ M * θ ^ ((m - M) / M)) := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              obtain ⟨u₀, t₀, _, hu₀, ht₀⟩ := hsrc_mem e he
              have hsrc_d : (edgeSrc e.2).1.depth ≤ N := by
                rw [← hu₀]; exact mem_treeBall.mp u₀.2
              have hdst_d : (edgeDst e.2).1.depth ≤ N + 1 := by
                have hge := ((mem_outerBdy G_R m S_R e).mp he).1
                rcases e with ⟨t, x | ⟨x, w⟩⟩
                · simp only [edgeDst_inl, edgeSrc_inl] at *; omega
                · have hd := depth_le_add_one_of_adj (treeBallGraph_adj.mp hge)
                  simp only [edgeDst_inr, edgeSrc_inr] at *; omega
              have hsh := sum_hasDiscretePath_treeBall_shift k R m (e.1.val + 1) m
                (by omega) le_rfl p q (edgeDst e.2) (by dsimp only [R]; omega)
              change π_R e * P_in e *
                  ∑ y : ↥(treeBall k R),
                    bernProb (stParam (treeBallGraph k R) m p q)
                      (fun ω ↦ HasDiscretePath (treeBallGraph k R) ω (e.1.val + 1)
                        (edgeDst e.2) m y) ≤ _
              rw [hsh]
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ_R e).1 (hP_in_nn e))
              have hih := ih (m - (e.1.val + 1)) (by omega)
              refine hih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              have hdiv : (m - M) / M ≤ (m - (e.1.val + 1)) / M :=
                Nat.div_le_div_right (by have := t₀.isLt; omega)
              exact pow_le_pow_of_le_one hθ0 hθ1 hdiv
          _ = (∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e) *
                ((1 + (k + 1 : ℝ) * p) ^ M * θ ^ ((m - M) / M)) := (Finset.sum_mul _ _ _).symm
      have hbdy_le :
          ∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e ≤
            discretePhi G_N M o_N p q S + boundaryError k N M p := by
        rw [← Finset.sum_filter_add_sum_filter_not (outerBdy G_R m S_R)
          (fun e ↦ (edgeDst e.2).1.depth ≤ N)]
        refine add_le_add ?_ ?_
        · have hsub_img :
              (outerBdy G_R m S_R).filter (fun e ↦ (edgeDst e.2).1.depth ≤ N) ⊆
                (outerBdy G_N M S).image ιE := by
            intro e he
            obtain ⟨he_bdy, hdst_le⟩ := Finset.mem_filter.mp he
            obtain ⟨hge, _, hnot_int⟩ := (mem_outerBdy G_R m S_R e).mp he_bdy
            obtain ⟨u₀, t₀, huS, hu₀, ht₀⟩ := hsrc_mem e he_bdy
            let w₀ : ↥(treeBall k N) := ⟨(edgeDst e.2).1, mem_treeBall.mpr hdst_le⟩
            let e₀ : Fin M × StepEdge ↥(treeBall k N) :=
              (t₀, match e.2 with | .inl _ => .inl u₀ | .inr _ => .inr (u₀, w₀))
            have he₀_img : ιE e₀ = e := by
              rcases e with ⟨t, x | ⟨x, w⟩⟩
              · exact Prod.ext (Fin.ext ht₀) (congrArg Sum.inl hu₀)
              · exact Prod.ext (Fin.ext ht₀)
                  (congrArg Sum.inr (Prod.ext hu₀ (Subtype.ext rfl)))
            have he₀_bdy : e₀ ∈ outerBdy G_N M S := by
              rw [mem_outerBdy]
              refine ⟨?_, ?_, ?_⟩
              · rcases e with ⟨t, x | ⟨x, w⟩⟩
                · trivial
                · dsimp only [e₀]
                  rw [isGraphEdge_inr]
                  refine (hιV_adj u₀ w₀).mp ?_
                  simpa [hu₀, w₀, ιV] using hge
              · rcases e with ⟨t, x | ⟨x, w⟩⟩ <;> exact huS
              · intro hi
                obtain ⟨hnext, _, hdstS⟩ := (isInteriorEdge_iff_src_dst S e₀).mp hi
                apply hnot_int
                refine (isInteriorEdge_iff_src_dst S_R e).mpr
                  ⟨by dsimp only [e₀] at hnext; omega, ?_, ?_⟩
                · exact ((mem_outerBdy G_R m S_R e).mp he_bdy).2.1
                · refine Finset.mem_image.mpr
                    ⟨(edgeDst e₀.2, ⟨e₀.1.val + 1, hnext⟩), hdstS, ?_⟩
                  rcases e with ⟨t, x | ⟨x, w⟩⟩
                  · exact Prod.ext hu₀ (Fin.ext (congrArg (· + 1) ht₀))
                  · exact Prod.ext (Subtype.ext rfl) (Fin.ext (congrArg (· + 1) ht₀))
            exact Finset.mem_image.mpr ⟨e₀, he₀_bdy, he₀_img⟩
          calc ∑ e ∈ (outerBdy G_R m S_R).filter (fun e ↦ (edgeDst e.2).1.depth ≤ N),
                  π_R e * P_in e
              ≤ ∑ e ∈ (outerBdy G_N M S).image ιE, π_R e * P_in e :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦
                  mul_nonneg (hπ_R _).1 (hP_in_nn _)
            _ = discretePhi G_N M o_N p q S := by
                rw [Finset.sum_image (fun _ _ _ _ h ↦ hιE_inj h), discretePhi_def]
                refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
                have hsrc_eq : edgeSrc (ιE e₀).2 = ιV (edgeSrc e₀.2) := by
                  rcases e₀ with ⟨t, x | ⟨x, y⟩⟩ <;> rfl
                have ht_eq : (ιE e₀).1.val = e₀.1.val := rfl
                dsimp only [P_in]
                rw [← hιE_param e₀, ht_eq, hsrc_eq, ← hιV_root]
                congr 1
                rw [bernProb_congr π_R (fun ω ↦ hpathIn_iff ω)]
                exact bernProb_comp_inj hιE_inj hιE_param
                  (fun ω' ↦ HasDiscretePathIn G_N ω' S 0 o_N e₀.1.val (edgeSrc e₀.2))
        · let F₂ := (outerBdy G_R m S_R).filter (fun e ↦ ¬ (edgeDst e.2).1.depth ≤ N)
          let D_N := Finset.univ.filter (fun u₀ : ↥(treeBall k N) ↦ u₀.1.depth = N)
          let adjR (u₀ : ↥(treeBall k N)) : Finset ↥(treeBall k R) :=
            Finset.univ.filter (fun w : ↥(treeBall k R) ↦ G_R.Adj (ιV u₀) w)
          let idxMap : Fin M × ↥(treeBall k N) × ↥(treeBall k R) →
              Fin m × StepEdge ↥(treeBall k R) :=
            fun z ↦ (⟨z.1.val, lt_of_lt_of_le z.1.isLt hm⟩, .inr (ιV z.2.1, z.2.2))
          have hidx_inj : Function.Injective idxMap := by
            rintro ⟨t₁, u₁, w₁⟩ ⟨t₂, u₂, w₂⟩ h
            simp only [idxMap, Prod.mk.injEq, Fin.ext_iff, Sum.inr.injEq] at h
            exact Prod.ext (Fin.ext h.1) (Prod.ext (hιV_inj h.2.1) h.2.2)
          let B : Finset (Fin M × ↥(treeBall k N) × ↥(treeBall k R)) :=
            Finset.univ.biUnion fun t₀ : Fin M ↦
              D_N.biUnion fun u₀ ↦ (adjR u₀).image (fun w ↦ (t₀, u₀, w))
          have hF₂_sub : F₂ ⊆ B.image idxMap := by
            intro e he
            obtain ⟨he_bdy, hdst_gt⟩ := Finset.mem_filter.mp he
            obtain ⟨hge, _, _⟩ := (mem_outerBdy G_R m S_R e).mp he_bdy
            obtain ⟨u₀, t₀, _, hu₀, ht₀⟩ := hsrc_mem e he_bdy
            have hu_d : u₀.1.depth ≤ N := mem_treeBall.mp u₀.2
            rcases e with ⟨t, x | ⟨x, w⟩⟩
            · simp only [edgeDst_inl] at hdst_gt
              simp only [edgeSrc_inl] at hu₀
              rw [← hu₀] at hdst_gt
              exact False.elim (hdst_gt hu_d)
            · simp only [edgeSrc_inr] at hu₀
              simp only [edgeDst_inr] at hdst_gt
              have hadj : G_R.Adj (ιV u₀) w := by simpa [hu₀] using hge
              have hwd := depth_le_add_one_of_adj (treeBallGraph_adj.mp hadj)
              have hu_eq : u₀.1.depth = N := by
                have : (ιV u₀).1.depth = u₀.1.depth := rfl
                omega
              refine Finset.mem_image.mpr ⟨(t₀, u₀, w), ?_, ?_⟩
              · refine Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ _,
                  Finset.mem_biUnion.mpr
                    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq⟩,
                      Finset.mem_image.mpr
                        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩⟩⟩
              · exact Prod.ext (Fin.ext ht₀) (congrArg Sum.inr (Prod.ext hu₀ rfl))
          let P_N (t₀ : Fin M) (u₀ : ↥(treeBall k N)) : ℝ :=
            bernProb π_N (fun ω' ↦ HasDiscretePath G_N ω' 0 o_N t₀.val u₀)
          have hterm_le (t₀ : Fin M) (u₀ : ↥(treeBall k N)) (w : ↥(treeBall k R))
              (hadj : G_R.Adj (ιV u₀) w) :
              π_R (idxMap (t₀, u₀, w)) * P_in (idxMap (t₀, u₀, w)) ≤
                p * P_N t₀ u₀ := by
            have hp_eq : π_R (idxMap (t₀, u₀, w)) = p := by
              dsimp only [π_R, idxMap]
              rw [stParam_apply, stepParam_inr_of_adj hadj]
            rw [hp_eq]
            refine mul_le_mul_of_nonneg_left ?_ hp0
            dsimp only [P_in, P_N]
            have hgoal : bernProb π_R (fun ω ↦
                HasDiscretePathIn G_R ω S_R 0 (ιV o_N) t₀.val (ιV u₀)) ≤
                bernProb π_N (fun ω' ↦ HasDiscretePath G_N ω' 0 o_N t₀.val u₀) := by
              rw [bernProb_congr π_R (fun ω ↦ hpathIn_iff ω),
                bernProb_comp_inj hιE_inj hιE_param
                  (fun ω' ↦ HasDiscretePathIn G_N ω' S 0 o_N t₀.val u₀)]
              exact bernProb_mono_pred hπ_N fun _ h ↦ h.toPath
            exact hgoal
          have hB_sum :
              ∑ z ∈ B, π_R (idxMap z) * P_in (idxMap z) ≤ boundaryError k N M p := by
            have hstep1 :
                ∑ z ∈ B, π_R (idxMap z) * P_in (idxMap z) ≤
                ∑ t₀ : Fin M, ∑ u₀ ∈ D_N, ∑ _w ∈ adjR u₀, p * P_N t₀ u₀ := by
              dsimp only [B]
              rw [Finset.sum_biUnion (by
                intro t₁ _ t₂ _ hne
                refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
                obtain ⟨_, _, hz₁⟩ := Finset.mem_biUnion.mp hz₁
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz₁
                obtain ⟨_, _, hz₂⟩ := Finset.mem_biUnion.mp hz₂
                obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz₂
                exact hne (Prod.mk.inj heq).1.symm)]
              refine Finset.sum_le_sum fun t₀ _ ↦ ?_
              rw [Finset.sum_biUnion (by
                intro u₁ _ u₂ _ hne
                refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz₁
                obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz₂
                exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm)]
              refine Finset.sum_le_sum fun u₀ _ ↦ ?_
              rw [Finset.sum_image (fun _ _ _ _ h ↦ by
                simp only [Prod.mk.injEq] at h; exact h.2.2)]
              exact Finset.sum_le_sum fun w hw ↦
                hterm_le t₀ u₀ w (Finset.mem_filter.mp hw).2
            refine hstep1.trans ?_
            have hinner (t₀ : Fin M) :
                ∑ u₀ ∈ D_N, ∑ _w ∈ adjR u₀, p * P_N t₀ u₀ ≤
                  (k + 1 : ℝ) * p * Real.exp (-(N : ℝ)) *
                    (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M := by
              have hcard_le :
                  ∑ u₀ ∈ D_N, ∑ _w ∈ adjR u₀, p * P_N t₀ u₀ ≤
                  ((k + 1 : ℝ) * p) * ∑ u₀ ∈ D_N, P_N t₀ u₀ := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun u₀ _ ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right ?_ (bernProb_nonneg hπ_N _)
                refine mul_le_mul_of_nonneg_right ?_ hp0
                exact_mod_cast card_adj_treeBallGraph_le k R (ιV u₀)
              refine hcard_le.trans ?_
              have hdep : ∑ u₀ ∈ D_N, P_N t₀ u₀ ≤
                  Real.exp (-(N : ℝ)) * (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ t₀.val :=
                sum_depth_eq_le_exp_neg k N M t₀.val t₀.isLt.le hp0 hp1 hq0 hq1
              have hpow : (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ t₀.val ≤
                  (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M :=
                pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) t₀.isLt.le
              have hcomb : ∑ u₀ ∈ D_N, P_N t₀ u₀ ≤
                  Real.exp (-(N : ℝ)) * (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M :=
                hdep.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
              calc ((k + 1 : ℝ) * p) * ∑ u₀ ∈ D_N, P_N t₀ u₀
                  ≤ ((k + 1 : ℝ) * p) *
                      (Real.exp (-(N : ℝ)) * (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M) :=
                    mul_le_mul_of_nonneg_left hcomb (by positivity)
                _ = (k + 1 : ℝ) * p * Real.exp (-(N : ℝ)) *
                      (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M := by ring
            calc ∑ t₀ : Fin M, ∑ u₀ ∈ D_N, ∑ _w ∈ adjR u₀, p * P_N t₀ u₀
                ≤ ∑ _t₀ : Fin M,
                    (k + 1 : ℝ) * p * Real.exp (-(N : ℝ)) *
                      (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ M :=
                  Finset.sum_le_sum fun t₀ _ ↦ hinner t₀
              _ = boundaryError k N M p := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    boundaryError_def]
                  ring
          calc ∑ e ∈ F₂, π_R e * P_in e
              ≤ ∑ e ∈ B.image idxMap, π_R e * P_in e :=
                Finset.sum_le_sum_of_subset_of_nonneg hF₂_sub fun _ _ _ ↦
                  mul_nonneg (hπ_R _).1 (hP_in_nn _)
            _ = ∑ z ∈ B, π_R (idxMap z) * P_in (idxMap z) :=
                Finset.sum_image fun _ _ _ _ h ↦ hidx_inj h
            _ ≤ boundaryError k N M p := hB_sum
      have hdiv_succ : (m - M) / M + 1 = m / M := by
        conv_rhs => rw [← Nat.sub_add_cancel hm]
        rw [Nat.add_div_right _ hM]
      calc treeDiscreteMass k p q m
          ≤ (∑ e ∈ outerBdy G_R m S_R, π_R e * P_in e) *
            ((1 + (k + 1 : ℝ) * p) ^ M * θ ^ ((m - M) / M)) := hstep_sum
        _ ≤ θ * ((1 + (k + 1 : ℝ) * p) ^ M * θ ^ ((m - M) / M)) :=
            mul_le_mul_of_nonneg_right (hbdy_le.trans hphi) (by positivity)
        _ = (1 + (k + 1 : ℝ) * p) ^ M * θ ^ ((m - M) / M + 1) := by rw [pow_succ']; ring
        _ = (1 + (k + 1 : ℝ) * p) ^ M * θ ^ (m / M) := by rw [hdiv_succ]

end RenewalContraction

/-! ### Logistic Trotter–Lie parameter asymptotics -/

section LogisticTrotterAsymptotics

private theorem one_sub_exp_neg_le_self (x : ℝ) :
    1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

private theorem sub_one_sub_exp_neg_le_sq {x : ℝ} (hx : 0 ≤ x) :
    x - (1 - Real.exp (-x)) ≤ x ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 - t + 1 - Real.exp (-t)
  have hg_deriv (t : ℝ) : HasDerivAt g (2 * t - 1 + Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s + 1) (2 * t - 1) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        rw [show (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ s * s from funext sq]
        exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).congr_deriv (by ring)
      simpa using (ha.fun_sub (hasDerivAt_id t)).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
      (Differentiable.differentiableOn fun t ↦ (hg_deriv t).differentiableAt) fun t ht ↦ ?_
    rw [(hg_deriv t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have hexp := Real.add_one_le_exp (-t)
    linarith
  have h0 : g 0 ≤ g x := hg_mono le_rfl hx hx
  dsimp only [g] at h0
  rw [neg_zero, Real.exp_zero] at h0
  linarith

private theorem tendsto_const_mul_inv_nat (c : ℝ) :
    Tendsto (fun M : ℕ ↦ c * (M : ℝ)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c
  rw [mul_zero] at h
  exact h

private theorem tendsto_mul_abs_one_sub_exp_sub {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * |(1 - Real.exp (-a * (T / M))) - a * (T / M)|)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_mul_inv_nat ((a * T) ^ 2))
  filter_upwards [Filter.eventually_gt_atTop 0] with M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let x : ℝ := a * (T / M)
  have hx0 : 0 ≤ x := by positivity
  have h1 := one_sub_exp_neg_le_self x
  have h2 := sub_one_sub_exp_neg_le_sq hx0
  have habs : |(1 - Real.exp (-x)) - x| ≤ x ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have heq : (M : ℝ) * x ^ 2 = (a * T) ^ 2 * (M : ℝ)⁻¹ := by
    dsimp only [x]; field_simp [hMpos.ne']
  calc (M : ℝ) * |(1 - Real.exp (-a * (T / M))) - a * (T / M)|
      = (M : ℝ) * |(1 - Real.exp (-x)) - x| := by
        dsimp only [x]; congr 2; ring_nf
    _ ≤ (M : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left habs hMpos.le
    _ = (a * T) ^ 2 * (M : ℝ)⁻¹ := heq

private theorem tendsto_mul_abs_logisticParam_p {lam T U : ℝ}
    (hlam : 0 ≤ lam) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    Tendsto (fun M : ℕ ↦
      (M : ℝ) * |logisticParam (1 - Real.exp (-lam * (T / M))) U -
        (Real.exp U * lam) * (T / M)|) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_mul_inv_nat (Real.exp (2 * U) * (lam * T) ^ 2))
  filter_upwards [Filter.eventually_gt_atTop 0] with M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let h : ℝ := lam * (T / M)
  let x : ℝ := 1 - Real.exp (-h)
  have hh0 : 0 ≤ h := by positivity
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hx_le : x ≤ h := one_sub_exp_neg_le_self h
  have hxh : |x - h| ≤ h ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    have hsq := sub_one_sub_exp_neg_le_sq hh0
    dsimp only [x]; linarith
  have hexpU : 1 ≤ Real.exp U := Real.one_le_exp hU
  have hden_ge : 1 ≤ (1 - x) + Real.exp U * x := by nlinarith
  have hden_pos : 0 < (1 - x) + Real.exp U * x := by linarith
  have hdiff : logisticParam x U - Real.exp U * x =
      -(Real.exp U * (Real.exp U - 1) * x ^ 2) / ((1 - x) + Real.exp U * x) := by
    rw [logisticParam_def]
    field_simp [hden_pos.ne']
    ring
  have hpart1 : |logisticParam x U - Real.exp U * x| ≤ Real.exp U * (Real.exp U - 1) * h ^ 2 := by
    rw [hdiff, abs_div, abs_neg, abs_of_pos hden_pos,
      abs_of_nonneg (by nlinarith [Real.exp_pos U, sq_nonneg x])]
    have hdiv : Real.exp U * (Real.exp U - 1) * x ^ 2 / ((1 - x) + Real.exp U * x) ≤
        Real.exp U * (Real.exp U - 1) * x ^ 2 :=
      div_le_self (by nlinarith [Real.exp_pos U, sq_nonneg x]) hden_ge
    refine hdiv.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx_le 2)
      (mul_nonneg (Real.exp_nonneg U) (sub_nonneg.mpr hexpU))
  have hpart2 : |Real.exp U * x - Real.exp U * h| ≤ Real.exp U * h ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos U)]
    exact mul_le_mul_of_nonneg_left hxh (Real.exp_nonneg U)
  have htri : |logisticParam x U - Real.exp U * h| ≤ Real.exp (2 * U) * h ^ 2 := by
    calc |logisticParam x U - Real.exp U * h|
        = |(logisticParam x U - Real.exp U * x) + (Real.exp U * x - Real.exp U * h)| := by
          ring_nf
      _ ≤ |logisticParam x U - Real.exp U * x| + |Real.exp U * x - Real.exp U * h| :=
          abs_add_le _ _
      _ ≤ Real.exp U * (Real.exp U - 1) * h ^ 2 + Real.exp U * h ^ 2 := add_le_add hpart1 hpart2
      _ = Real.exp (2 * U) * h ^ 2 := by
          rw [show 2 * U = U + U by ring, Real.exp_add]; ring
  have heq_arg : 1 - Real.exp (-lam * (T / M)) = x := by
    dsimp only [x, h]; congr 2; ring
  have heq_rhs : (Real.exp U * lam) * (T / M) = Real.exp U * h := by dsimp only [h]; ring
  rw [heq_arg, heq_rhs]
  calc (M : ℝ) * |logisticParam x U - Real.exp U * h|
      ≤ (M : ℝ) * (Real.exp (2 * U) * h ^ 2) := mul_le_mul_of_nonneg_left htri hMpos.le
    _ = Real.exp (2 * U) * (lam * T) ^ 2 * (M : ℝ)⁻¹ := by
        dsimp only [h]; field_simp [hMpos.ne']

private theorem tendsto_mul_abs_one_sub_logisticParam_q {T U : ℝ} (hT : 0 < T) (hU : 0 ≤ U) :
    Tendsto (fun M : ℕ ↦
      (M : ℝ) * |(1 - logisticParam (Real.exp (-(T / M))) U) -
        Real.exp (-U) * (T / M)|) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_mul_inv_nat (3 * Real.exp (-U) * T ^ 2))
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 * T)
  filter_upwards [Filter.eventually_ge_atTop (max M₁ 1)] with M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right M₁ 1).trans hM))
  have hMgt : 2 * T < (M : ℝ) := hM₁.trans_le (Nat.cast_le.mpr ((le_max_left M₁ 1).trans hM))
  let h : ℝ := T / M
  let q : ℝ := Real.exp (-h)
  let y : ℝ := 1 - q
  have hh0 : 0 < h := div_pos hT hMpos
  have hh_le : h ≤ 1 / 2 := by
    dsimp only [h]; rw [div_le_iff₀ hMpos]; linarith
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy0 : 0 ≤ y := sub_nonneg.mpr hq1.le
  have hy_le : y ≤ h := one_sub_exp_neg_le_self h
  have hq_ge : 1 / 2 ≤ q := by linarith
  have hyh : |y - h| ≤ h ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    have hsq := sub_one_sub_exp_neg_le_sq hh0.le
    dsimp only [y, q]; linarith
  have hden_ge : Real.exp U / 2 ≤ y + Real.exp U * q := by
    nlinarith [Real.exp_pos U]
  have hden_pos : 0 < y + Real.exp U * q := lt_of_lt_of_le (by positivity) hden_ge
  have hcomp : 1 - logisticParam q U = y / (y + Real.exp U * q) :=
    one_sub_logisticParam hq0 hq1 U
  have hdiff : (1 - logisticParam q U) - Real.exp (-U) * y =
      (1 - Real.exp (-U)) * y ^ 2 / (y + Real.exp U * q) := by
    rw [hcomp]
    have hmul_exp : Real.exp (-U) * Real.exp U = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hden_pos.ne']
    have hq_eq : q = 1 - y := by dsimp only [y]; ring
    rw [hq_eq]
    linear_combination -y * (1 - y) * hmul_exp
  have h1m : 0 ≤ 1 - Real.exp (-U) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1m_le : 1 - Real.exp (-U) ≤ 1 := by linarith [Real.exp_pos (-U)]
  have hpart1 : |(1 - logisticParam q U) - Real.exp (-U) * y| ≤
      2 * Real.exp (-U) * h ^ 2 := by
    rw [hdiff, abs_div, abs_of_pos hden_pos, abs_of_nonneg (mul_nonneg h1m (sq_nonneg y))]
    have hdiv : (1 - Real.exp (-U)) * y ^ 2 / (y + Real.exp U * q) ≤
        y ^ 2 / (Real.exp U / 2) := by
      refine div_le_div₀ (sq_nonneg y) ?_ (by positivity) hden_ge
      nlinarith [sq_nonneg y]
    have hrew : y ^ 2 / (Real.exp U / 2) = 2 * Real.exp (-U) * y ^ 2 := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos U).ne']
    rw [hrew] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy_le 2) (by positivity))
  have hpart2 : |Real.exp (-U) * y - Real.exp (-U) * h| ≤ Real.exp (-U) * h ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-U))]
    exact mul_le_mul_of_nonneg_left hyh (Real.exp_nonneg _)
  have htri : |(1 - logisticParam q U) - Real.exp (-U) * h| ≤
      3 * Real.exp (-U) * h ^ 2 := by
    calc |(1 - logisticParam q U) - Real.exp (-U) * h|
        = |((1 - logisticParam q U) - Real.exp (-U) * y) +
            (Real.exp (-U) * y - Real.exp (-U) * h)| := by ring_nf
      _ ≤ |(1 - logisticParam q U) - Real.exp (-U) * y| +
            |Real.exp (-U) * y - Real.exp (-U) * h| := abs_add_le _ _
      _ ≤ 2 * Real.exp (-U) * h ^ 2 + Real.exp (-U) * h ^ 2 := add_le_add hpart1 hpart2
      _ = 3 * Real.exp (-U) * h ^ 2 := by ring
  calc (M : ℝ) * |(1 - logisticParam q U) - Real.exp (-U) * h|
      ≤ (M : ℝ) * (3 * Real.exp (-U) * h ^ 2) := mul_le_mul_of_nonneg_left htri hMpos.le
    _ = 3 * Real.exp (-U) * T ^ 2 * (M : ℝ)⁻¹ := by
        dsimp only [h]; field_simp [hMpos.ne']

end LogisticTrotterAsymptotics

/-! ### Uniform subcritical mass contraction -/

section UniformSubcriticalContraction

/-- **Uniform subcritical single-site mass contraction**: for every `k : ℕ` and every infection
rate `rate` strictly below `contactCritRate (regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))`,
there exist `lam₀ ≥ rate` (`0 < lam₀`) and a uniform time `t₀ > 0` such that on every finite
graph `G` of maximum degree at most `k + 1` and every starting vertex `x₀`,
`contactSemigroup G lam₀ t₀ infectedMassObs {x₀} ≤ 1 / 2`. -/
theorem exists_time_infectedMass_le_half_regularTree (k : ℕ) (rate : ℝ)
    (hrate : ENNReal.ofReal rate <
      contactCritRate (regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))) :
    ∃ (lam₀ t₀ : ℝ), 0 < lam₀ ∧ rate ≤ lam₀ ∧ 0 < t₀ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        (∀ u : V, (G.neighborSet u).ncard ≤ k + 1) →
        ∀ x₀ : V, contactSemigroup G lam₀ t₀ infectedMassObs {x₀} ≤ 1 / 2 := by
  let c : ℝ≥0∞ := contactCritRate (regularTreeBranchGraph k) .base
  have hrate_c : ENNReal.ofReal rate < c := hrate
  have hrate' : ENNReal.ofReal (max rate 0) < c := by
    have hof : ENNReal.ofReal (max rate 0) = ENNReal.ofReal rate := by
      by_cases h : 0 ≤ rate
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
    rwa [hof]
  obtain ⟨lam₀, lam₁, hlam₀_pos, hrate_le, hlam_lt, hlam₁_lt⟩ :
      ∃ lam₀ lam₁ : ℝ,
        0 < lam₀ ∧ rate ≤ lam₀ ∧ lam₀ < lam₁ ∧ ENNReal.ofReal lam₁ < c := by
    let r : ℝ := max rate 0
    have hr0 : 0 ≤ r := le_max_right rate 0
    have hr_ge : rate ≤ r := le_max_left rate 0
    by_cases hc : c = ⊤
    · refine ⟨r + 1, r + 2, by linarith, by linarith, by linarith, ?_⟩
      rw [hc]; exact ENNReal.ofReal_lt_top
    · let c₀ : ℝ := c.toReal
      have hc₀ : ENNReal.ofReal c₀ = c := ENNReal.ofReal_toReal hc
      have hrc : r < c₀ := by
        by_contra hle
        push Not at hle
        have := ENNReal.ofReal_le_ofReal hle
        rw [hc₀] at this
        exact (not_le_of_gt hrate') this
      refine ⟨(2 * r + c₀) / 3, (r + 2 * c₀) / 3, by linarith, by linarith, by linarith, ?_⟩
      rw [← hc₀]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hlam₁_pos : 0 < lam₁ := hlam₀_pos.trans hlam_lt
  have htheta : contactTheta (regularTreeBranchGraph k) lam₁ {.base} = 0 := by
    rw [← contactThetaVert_apply]
    refine contactThetaVert_eq_zero_of_lt_contactCritRate (regularTreeBranchGraph k) ?_
    rwa [max_eq_left hlam₁_pos.le]
  let U : ℝ := Real.log (lam₁ / lam₀) / 2
  have hU_pos : 0 < U :=
    div_pos (Real.log_pos ((one_lt_div hlam₀_pos).mpr hlam_lt)) zero_lt_two
  have hexp2U : Real.exp (2 * U) * lam₀ = lam₁ := by
    have h2U : 2 * U = Real.log (lam₁ / lam₀) := by dsimp only [U]; ring
    rw [h2U, Real.exp_log (div_pos hlam₁_pos hlam₀_pos), div_mul_cancel₀ _ hlam₀_pos.ne']
  let ε : ℝ := (1 - Real.exp (-U / 2)) / 2
  have hε_pos : 0 < ε :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) zero_lt_two
  have hlim_exh :
      Tendsto (fun t : ℝ ↦ exhaustionSurvProb (regularTreeBranchGraph k) lam₁ t {.base})
        atTop (𝓝 0) := by
    simpa [htheta] using tendsto_exhaustionSurvProb_atTop (regularTreeBranchGraph k) lam₁ {.base}
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (hlim_exh.eventually (gt_mem_nhds hε_pos))
  let T₁ : ℝ := max t₁ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right t₁ 1)
  have hT₁_surv : exhaustionSurvProb (regularTreeBranchGraph k) lam₁ T₁ {.base} < ε :=
    ht₁ T₁ (le_max_left t₁ 1)
  let T₀ : ℝ := Real.exp U * T₁
  have hT₀_pos : 0 < T₀ := mul_pos (Real.exp_pos U) hT₁_pos
  let K₁ : ℝ :=
    (k + 1 : ℝ) * (lam₀ * T₀) * Real.exp ((k + 1 : ℝ) * lam₀ * T₀ * Real.exp 1)
  have hK₁_nn : 0 ≤ K₁ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * K₁)
  have hN_err : K₁ * Real.exp (-(N : ℝ)) < 1 / 4 := by
    have hexp_gt : 4 * K₁ < Real.exp (N : ℝ) :=
      hN.trans_le (by linarith [Real.add_one_le_exp (N : ℝ)])
    have hmul := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-(N : ℝ)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hL_lim :
      Tendsto (fun L : ℕ ↦ Real.exp ((k + 1 : ℝ) * lam₀ * T₀) * (3 / 4 : ℝ) ^ L)
        atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (Real.exp ((k + 1 : ℝ) * lam₀ * T₀))
    rw [mul_zero] at h
    exact h
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (hL_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let L : ℕ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_right L₀ 1)
  have hL_bd : Real.exp ((k + 1 : ℝ) * lam₀ * T₀) * (3 / 4 : ℝ) ^ L ≤ 1 / 4 :=
    (hL₀ L (le_max_left L₀ 1)).le
  let p₀ : ℕ → ℝ := fun M ↦ 1 - Real.exp (-lam₀ * (T₀ / M))
  let q₀ : ℕ → ℝ := fun M ↦ Real.exp (-(T₀ / M))
  have hp₀_bounds (M : ℕ) (hM : 0 < M) : 0 < p₀ M ∧ p₀ M < 1 := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have harg : 0 < lam₀ * (T₀ / M) := by positivity
    refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), ?_⟩
    linarith [Real.exp_pos (-lam₀ * (T₀ / M))]
  have hq₀_bounds (M : ℕ) (hM : 0 < M) : 0 < q₀ M ∧ q₀ M < 1 := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩
  have hbdy_lt (M : ℕ) (hM : 0 < M) : boundaryError k N M (p₀ M) < 1 / 4 := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hp_le : p₀ M ≤ lam₀ * (T₀ / M) := by
      have harg : -lam₀ * (T₀ / M) = -(lam₀ * (T₀ / M)) := by ring
      dsimp only [p₀]; rw [harg]
      exact one_sub_exp_neg_le_self _
    have hMp_le : p₀ M * (M : ℝ) ≤ lam₀ * T₀ := by
      have := mul_le_mul_of_nonneg_right hp_le hMpos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hMpos.ne'] at this
    have hpow_le : (1 + (k + 1 : ℝ) * p₀ M * Real.exp 1) ^ M ≤
        Real.exp ((k + 1 : ℝ) * lam₀ * T₀ * Real.exp 1) := by
      calc (1 + (k + 1 : ℝ) * p₀ M * Real.exp 1) ^ M
          ≤ (Real.exp ((k + 1 : ℝ) * p₀ M * Real.exp 1)) ^ M :=
            pow_le_pow_left₀ (by have := (hp₀_bounds M hM).1; positivity)
              (by linarith [Real.add_one_le_exp ((k + 1 : ℝ) * p₀ M * Real.exp 1)]) M
        _ = Real.exp ((M : ℝ) * ((k + 1 : ℝ) * p₀ M * Real.exp 1)) :=
            (Real.exp_nat_mul _ M).symm
        _ ≤ Real.exp ((k + 1 : ℝ) * lam₀ * T₀ * Real.exp 1) := by
            apply Real.exp_le_exp.mpr
            have : (M : ℝ) * ((k + 1 : ℝ) * p₀ M * Real.exp 1) =
                (k + 1 : ℝ) * (p₀ M * (M : ℝ)) * Real.exp 1 := by ring
            rw [this]
            have h1 : (k + 1 : ℝ) * (p₀ M * (M : ℝ)) ≤ (k + 1 : ℝ) * (lam₀ * T₀) :=
              mul_le_mul_of_nonneg_left hMp_le (by positivity)
            nlinarith [Real.exp_pos 1]
    have hle : boundaryError k N M (p₀ M) ≤ K₁ * Real.exp (-(N : ℝ)) := by
      rw [boundaryError_def]
      dsimp only [K₁]
      have h1 : (k + 1 : ℝ) * p₀ M * (M : ℝ) * Real.exp (-(N : ℝ)) ≤
          (k + 1 : ℝ) * (lam₀ * T₀) * Real.exp (-(N : ℝ)) := by
        have : (k + 1 : ℝ) * p₀ M * (M : ℝ) = (k + 1 : ℝ) * (p₀ M * (M : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMp_le (by positivity)) (Real.exp_nonneg _)
      calc (k + 1 : ℝ) * p₀ M * (M : ℝ) * Real.exp (-(N : ℝ)) *
              (1 + (k + 1 : ℝ) * p₀ M * Real.exp 1) ^ M
          ≤ (k + 1 : ℝ) * (lam₀ * T₀) * Real.exp (-(N : ℝ)) *
              Real.exp ((k + 1 : ℝ) * lam₀ * T₀ * Real.exp 1) :=
            mul_le_mul h1 hpow_le (by have := (hp₀_bounds M hM).1; positivity) (by positivity)
        _ = (k + 1 : ℝ) * (lam₀ * T₀) *
              Real.exp ((k + 1 : ℝ) * lam₀ * T₀ * Real.exp 1) *
              Real.exp (-(N : ℝ)) := by ring
    exact hle.trans_lt hN_err
  have hsurv_lim :
      Tendsto (fun M : ℕ ↦
        ((discreteOp (treeBallGraph k N) (logisticParam (p₀ M) U)
          (logisticParam (q₀ M) U))^[M] contactSurvObs) {treeBallRoot k N})
      atTop (𝓝 (contactSemigroup (treeBallGraph k N) lam₁ T₁ contactSurvObs
        {treeBallRoot k N})) := by
    have hlam_eq : Real.exp U * lam₀ / Real.exp (-U) = lam₁ := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp U * lam₀), ← mul_assoc,
        ← Real.exp_add, show U + U = 2 * U by ring, hexp2U]
    have htime_eq : Real.exp (-U) * T₀ = T₁ := by
      dsimp only [T₀]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [← hlam_eq, ← htime_eq]
    refine tendsto_discreteOp_iter_contactSemigroup (treeBallGraph k N)
      (by positivity) (Real.exp_pos (-U)) hT₀_pos.le ?_ ?_ ?_ contactSurvObs {treeBallRoot k N}
    · filter_upwards [Filter.eventually_gt_atTop 0] with M hM
      obtain ⟨hp1, hp2⟩ := hp₀_bounds M hM
      obtain ⟨hq1, hq2⟩ := hq₀_bounds M hM
      exact ⟨(logisticParam_pos hp1 hp2 U).le, (logisticParam_lt_one hp1 hp2 U).le,
        (logisticParam_pos hq1 hq2 U).le, (logisticParam_lt_one hq1 hq2 U).le⟩
    · exact tendsto_mul_abs_logisticParam_p hlam₀_pos.le hT₀_pos.le hU_pos.le
    · exact tendsto_mul_abs_one_sub_logisticParam_q hT₀_pos hU_pos.le
  have hsurv_ball_lt :
      contactSemigroup (treeBallGraph k N) lam₁ T₁ contactSurvObs {treeBallRoot k N} <
        1 - Real.exp (-U / 2) := by
    rw [contactSemigroup_treeBallGraph_eq_finiteSubgraphSurv]
    have hsub : ({RegularTreeBranch.base} : Finset (RegularTreeBranch k)) ⊆ treeBall k N := by
      intro x hx; rw [Finset.mem_singleton.mp hx, mem_treeBall]; simp
    have hle := le_exhaustionSurvProb (regularTreeBranchGraph k) lam₁ hT₁_pos.le hsub
    have hlt_eps :
        finiteSubgraphSurv (regularTreeBranchGraph k) lam₁ T₁ (treeBall k N) {.base} < ε :=
      hle.trans_lt hT₁_surv
    have hε_lt : ε < 1 - Real.exp (-U / 2) := by
      linarith [show ε = (1 - Real.exp (-U / 2)) / 2 from rfl, hε_pos]
    exact hlt_eps.trans hε_lt
  obtain ⟨M₀, hM₀⟩ :=
    Filter.eventually_atTop.mp (hsurv_lim.eventually (gt_mem_nhds hsurv_ball_lt))
  have htree_le (M : ℕ) (hM : max M₀ 1 ≤ M) :
      treeDiscreteMass k (p₀ M) (q₀ M) (L * M) ≤ 1 / 4 := by
    have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M₀ 1).trans hM)
    have hM_ge : M₀ ≤ M := (le_max_left M₀ 1).trans hM
    obtain ⟨hp1, hp2⟩ := hp₀_bounds M hMpos
    obtain ⟨hq1, hq2⟩ := hq₀_bounds M hMpos
    obtain ⟨S, hroot, hphi_lt⟩ := exists_small_discretePhi_of_survProb_lt (treeBallGraph k N)
      hMpos (treeBallRoot k N) hp1 hp2 hq1 hq2 hU_pos.le (hM₀ M hM_ge)
    have hsum_le : discretePhi (treeBallGraph k N) M (treeBallRoot k N) (p₀ M) (q₀ M) S +
        boundaryError k N M (p₀ M) ≤ 3 / 4 := by
      linarith [hbdy_lt M hMpos]
    have hmass := treeDiscreteMass_le_of_discretePhi_le k N M hMpos hp1.le hp2.le hq1.le hq2.le
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) hroot hsum_le (L * M)
    rw [Nat.mul_div_cancel L hMpos] at hmass
    have hMcast : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
    have hp_le : p₀ M ≤ lam₀ * (T₀ / M) := by
      have harg : -lam₀ * (T₀ / M) = -(lam₀ * (T₀ / M)) := by ring
      dsimp only [p₀]; rw [harg]
      exact one_sub_exp_neg_le_self _
    have hpow : (1 + (k + 1 : ℝ) * p₀ M) ^ M ≤ Real.exp ((k + 1 : ℝ) * lam₀ * T₀) := by
      calc (1 + (k + 1 : ℝ) * p₀ M) ^ M
          ≤ (Real.exp ((k + 1 : ℝ) * p₀ M)) ^ M :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp ((k + 1 : ℝ) * p₀ M)]) M
        _ = Real.exp ((M : ℝ) * ((k + 1 : ℝ) * p₀ M)) := (Real.exp_nat_mul _ M).symm
        _ ≤ Real.exp ((k + 1 : ℝ) * lam₀ * T₀) := by
            apply Real.exp_le_exp.mpr
            have h1 : (M : ℝ) * p₀ M ≤ lam₀ * T₀ := by
              have := mul_le_mul_of_nonneg_left hp_le hMcast.le
              rwa [← mul_assoc, mul_comm (M : ℝ) lam₀, mul_assoc,
                mul_div_cancel₀ _ hMcast.ne'] at this
            have hrew : (M : ℝ) * ((k + 1 : ℝ) * p₀ M) =
                (k + 1 : ℝ) * ((M : ℝ) * p₀ M) := by ring
            rw [hrew]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hmass.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans hL_bd)
  refine ⟨lam₀, (L : ℝ) * T₀, hlam₀_pos, hrate_le, by positivity,
    fun V _ G hdeg x₀ ↦ ?_⟩
  let T_tot : ℝ := (L : ℝ) * T₀
  have hT_tot_pos : 0 < T_tot := by positivity
  let p_L : ℕ → ℝ := fun n ↦ 1 - Real.exp (-lam₀ * (T_tot / n))
  let q_L : ℕ → ℝ := fun n ↦ Real.exp (-(T_tot / n))
  have hlim_G :
      Tendsto (fun n : ℕ ↦ ((discreteOp G (p_L n) (q_L n))^[n] infectedMassObs) {x₀})
        atTop (𝓝 (contactSemigroup G lam₀ T_tot infectedMassObs {x₀})) := by
    have h1 : lam₀ / 1 = lam₀ := div_one lam₀
    have h2 : (1 : ℝ) * T_tot = T_tot := one_mul T_tot
    rw [← h1, ← h2]
    refine tendsto_discreteOp_iter_contactSemigroup G hlam₀_pos.le zero_lt_one hT_tot_pos.le
      ?_ ?_ ?_ infectedMassObs {x₀}
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have harg : 0 < lam₀ * (T_tot / n) := by positivity
      refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
        by linarith [Real.exp_pos (-lam₀ * (T_tot / n))],
        (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
    · exact tendsto_mul_abs_one_sub_exp_sub hlam₀_pos.le hT_tot_pos.le
    · simpa [q_L] using tendsto_mul_abs_one_sub_exp_sub zero_le_one hT_tot_pos.le
  have hsubseq : Tendsto (fun M : ℕ ↦ L * M) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by nlinarith⟩
  have hlim_sub := hlim_G.comp hsubseq
  have hbd_ev : ∀ᶠ M : ℕ in atTop,
      ((discreteOp G (p_L (L * M)) (q_L (L * M)))^[L * M] infectedMassObs) {x₀} ≤ 1 / 4 := by
    filter_upwards [Filter.eventually_ge_atTop (max M₀ 1)] with M hM
    have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M₀ 1).trans hM)
    have hLcast : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
    have hratio : T_tot / ((L * M : ℕ) : ℝ) = T₀ / (M : ℝ) := by
      dsimp only [T_tot]; push_cast; field_simp [hLcast]
    have hp_eq : p_L (L * M) = p₀ M := by dsimp only [p_L, p₀]; rw [hratio]
    have hq_eq : q_L (L * M) = q₀ M := by dsimp only [q_L, q₀]; rw [hratio]
    rw [hp_eq, hq_eq]
    obtain ⟨hp1, hp2⟩ := hp₀_bounds M hMpos
    obtain ⟨hq1, hq2⟩ := hq₀_bounds M hMpos
    exact (discreteOp_iter_infectedMassObs_le_treeDiscreteMass G hdeg
      hp1.le hp2.le hq1.le hq2.le (L * M) x₀).trans (htree_le M hM)
  have hle_qtr : contactSemigroup G lam₀ T_tot infectedMassObs {x₀} ≤ 1 / 4 :=
    le_of_tendsto hlim_sub hbd_ev
  linarith

end UniformSubcriticalContraction

end ProbabilityTheory

end
