module

public import PaperLib.Analysis.MeromorphicDifference.LocalFactorization

import PaperLib.Analysis.Meromorphic.MittagLeffler
import PaperLib.Analysis.Meromorphic.WeierstrassFactorization

/-!
# Meromorphic Gauge Desingularization of Invertible Difference Systems

This module proves that every invertible meromorphic matrix
$A \in \mathrm{GL}_m(\mathcal{M}(\mathbb{C}))$ is meromorphically gauge-equivalent to an entire
pointwise-invertible matrix $F : \mathbb{C} \to \mathrm{GL}_m(\mathbb{C})$:
there exists $P \in \mathrm{GL}_m(\mathcal{M}(\mathbb{C}))$ such that
$T_1(P) A P^{-1} = \mathrm{ofEntireMatrix}(F)$.

## Proof structure

1. **Global Hermite interpolation (`exists_entire_order_sub_ge`)**: given a closed discrete set
   $T \subset \mathbb{C}$, nonnegative jet orders $N : \mathbb{C} \to \mathbb{N}$ supported in $T$,
   and local germs $f_w$ regular at $w \in T$, Weierstrass divisor realization
   (`Complex.exists_differentiable_divisor_eq_natCast`) and Mittag-Leffler principal-part synthesis
   (`TauCeti.exists_meromorphicNFOn_principalPart_eq`) produce an entire meromorphic function $u$
   with $\mathrm{ord}_w(u - f_w) \ge N(w)$ for all $w \in T$.
2. **Signed divisor realization (`exists_meromorphic_order_eq`)**: via
   `Complex.exists_coprime_entire_divisor_eq`, any locally finitely supported integer divisor
   is realized by an element of $\mathcal{M}(\mathbb{C})$.
3. **Strip-orbit local germs (`stripGerm`)**: anchored by $1$ on $\{0 \le \mathrm{Re}(z) < 1\}$
   and propagated to every vertical strip $\{n \le \mathrm{Re}(z) < n + 1\}$ so that
   $T_1(\mathrm{stripGerm}(w + 1)) \cdot A \cdot \mathrm{stripGerm}(w)^{-1} = 1$ globally.
   Local Smith + unitriangular factorization (`exists_diag_factor_at`,
   `exists_unitriangular_factor_at`) and global interpolation produce $P = D \prod_{r=0}^{2m} E_r$
   with $P \cdot \mathrm{stripGerm}(w)^{-1} \in \mathrm{GL}_m(\mathcal{O}_w)$ everywhere,
   yielding `exists_gauge_entire_isUnit`.

## Main declarations

- `TauCeti.RiemannSurface.MeromorphicFunction.exists_gauge_entire_isUnit`: global meromorphic
  gauge desingularization of any $A \in \mathrm{GL}_m(\mathcal{M}(\mathbb{C}))$ to an entire
  pointwise-invertible matrix.
-/

public noncomputable section

open Filter Function OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Closed-discrete topology and global interpolation -/

section GlobalInterpolation

private lemma isClosed_of_finite_closedBall_inter {T : Set ℂ}
    (hT : ∀ R : ℝ, (Metric.closedBall (0 : ℂ) R ∩ T).Finite) : IsClosed T := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  have hsub : Metric.ball z 1 ∩ T ⊆ Metric.closedBall (0 : ℂ) (‖z‖ + 1) ∩ T := by
    intro w ⟨hwb, hwT⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hwT⟩
    have hdist : ‖w - z‖ < 1 := mem_ball_iff_norm.mp hwb
    have := norm_add_le (w - z) z
    rw [sub_add_cancel] at this
    linarith
  have hfin : (Metric.ball z 1 ∩ T).Finite := (hT (‖z‖ + 1)).subset hsub
  refine ⟨Metric.ball z 1 \ (Metric.ball z 1 ∩ T), ?_, Metric.isOpen_ball.sdiff hfin.isClosed, ?_⟩
  · intro w ⟨hwb, hwnot⟩ hwT
    exact hwnot ⟨hwb, hwT⟩
  · exact ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ hz h.2⟩

private lemma isDiscrete_of_finite_closedBall_inter {T : Set ℂ}
    (hT : ∀ R : ℝ, (Metric.closedBall (0 : ℂ) R ∩ T).Finite) : IsDiscrete T := by
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  intro x
  have hsub : Metric.ball x.1 1 ∩ T ⊆ Metric.closedBall (0 : ℂ) (‖x.1‖ + 1) ∩ T := by
    intro w ⟨hwb, hwT⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hwT⟩
    have hdist : ‖w - x.1‖ < 1 := mem_ball_iff_norm.mp hwb
    have := norm_add_le (w - x.1) x.1
    rw [sub_add_cancel] at this
    linarith
  have hfin : ((Metric.ball x.1 1 ∩ T) \ {x.1}).Finite :=
    ((hT (‖x.1‖ + 1)).subset hsub).sdiff
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball x.1 1 \ ((Metric.ball x.1 1 ∩ T) \ {x.1}),
    Metric.isOpen_ball.sdiff hfin.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyb, hynot⟩
    by_contra hyx
    have hyne : y.1 ≠ x.1 := fun h ↦ hyx (Subtype.ext h)
    exact hynot ⟨⟨hyb, y.2⟩, hyne⟩
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ h.2 rfl⟩

private def mkLocallyFinsupp {α : Type*} [Zero α] {T : Set ℂ}
    (hT : ∀ R : ℝ, (Metric.closedBall (0 : ℂ) R ∩ T).Finite)
    (f : ℂ → α) (hf : ∀ z ∉ T, f z = 0) : Function.locallyFinsupp ℂ α where
  toFun := f
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := fun z _ ↦ by
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, ?_⟩
    refine (hT (‖z‖ + 1)).subset fun w ⟨hwb, hwf⟩ ↦ ⟨?_, ?_⟩
    · refine mem_closedBall_zero_iff.mpr ?_
      have hdist : ‖w - z‖ < 1 := mem_ball_iff_norm.mp hwb
      have := norm_add_le (w - z) z
      rw [sub_add_cancel] at this
      linarith
    · by_contra hwT
      exact hwf (hf w hwT)

private lemma meromorphicAt_finitePart_complex (f : MeromorphicFunction ℂ) (w : ℂ) :
    _root_.MeromorphicAt f.finitePart w := by
  have hm := f.meromorphicAt_finitePart w
  rw [TauCeti.RiemannSurface.meromorphicAt_def] at hm
  simpa [chartAt_self_eq] using hm

private lemma order_eq_root_meromorphicOrderAt (f : MeromorphicFunction ℂ) (w : ℂ) :
    order w f = _root_.meromorphicOrderAt f.finitePart w := by
  rw [order_apply, TauCeti.RiemannSurface.meromorphicOrderAt_def]
  simp [chartAt_self_eq]

private lemma meromorphicGerms_mk_sub {a : ℂ} {f g : ℂ → ℂ}
    (hf : _root_.MeromorphicAt f a) (hg : _root_.MeromorphicAt g a) :
    TauCeti.meromorphicGerms.mk (f - g) (hf.sub hg) =
      TauCeti.meromorphicGerms.mk f hf - TauCeti.meromorphicGerms.mk g hg := by
  apply Subtype.ext
  simp only [TauCeti.meromorphicGerms.coe_mk, AddSubgroupClass.coe_sub, Germ.coe_sub]

/-- Global Hermite interpolation of holomorphic jets along a closed discrete subset $T \subset
\mathbb{C}$: produces a pole-free meromorphic function $u$ agreeing with $f_w$ to order at least
$N(w)$ at every $w \in T$. -/
private lemma exists_entire_order_sub_ge {T : Set ℂ}
    (hT : ∀ R : ℝ, (Metric.closedBall (0 : ℂ) R ∩ T).Finite)
    (N : ℂ → ℕ) (hN : ∀ z ∉ T, N z = 0)
    (f : ℂ → MeromorphicFunction ℂ) (hf : ∀ w ∈ T, 0 ≤ order w (f w)) :
    ∃ u : MeromorphicFunction ℂ,
      (∀ z : ℂ, 0 ≤ order z u) ∧ ∀ w ∈ T, ((N w : ℤ) : WithTop ℤ) ≤ order w (u - f w) := by
  classical
  have hTc : IsClosed T := isClosed_of_finite_closedBall_inter hT
  have hTd : IsDiscrete T := isDiscrete_of_finite_closedBall_inter hT
  let Dnat : Function.locallyFinsupp ℂ ℕ := mkLocallyFinsupp hT N hN
  obtain ⟨g, hg_diff, -, -, -, hg_ord, -⟩ :=
    Complex.exists_differentiable_divisor_eq_natCast Dnat
  let gM : MeromorphicFunction ℂ := ofEntire hg_diff
  have hgM_ord : ∀ z : ℂ, order z gM = ((N z : ℤ) : WithTop ℤ) := fun z ↦ by
    rw [order_ofEntire_eq, hg_ord z]
    rfl
  have hgM_ne : gM ≠ 0 := by
    intro h0
    have h := hgM_ord 0
    rw [h0, (order 0).map_zero] at h
    exact WithTop.top_ne_coe h
  let q : ℂ → MeromorphicFunction ℂ := fun w ↦ f w / gM
  let P : ℂ → Polynomial ℂ := fun w ↦
    if w ∈ T then
      TauCeti.meromorphicGerms.principalPart
        (TauCeti.meromorphicGerms.mk (q w).finitePart (meromorphicAt_finitePart_complex (q w) w))
    else 0
  have hP0 : ∀ w : ℂ, (P w).coeff 0 = 0 := fun w ↦ by
    dsimp only [P]; split_ifs
    · exact TauCeti.meromorphicGerms.coeff_zero_principalPart _
    · simp
  have hPT : ∀ w ∉ T, P w = 0 := fun w hw ↦ by simp [P, hw]
  obtain ⟨h, hh_nf, hh_an, hh_pp⟩ :=
    TauCeti.exists_meromorphicNFOn_principalPart_eq hTc hTd hP0 hPT
  have hh_mero : ∀ z : ℂ, _root_.MeromorphicAt h z := meromorphicOn_univ.mp hh_nf.meromorphicOn
  let hM : MeromorphicFunction ℂ := ofMeromorphic fun z ↦ by
    rw [TauCeti.RiemannSurface.meromorphicAt_def]
    simpa [chartAt_self_eq] using hh_mero z
  have hhM_ev : ∀ w : ℂ, hM.finitePart =ᶠ[𝓝[≠] w] h := fun w ↦
    finitePart_ofMeromorphic_eventuallyEq _ w
  let u : MeromorphicFunction ℂ := gM * hM
  have hsub_ge : ∀ w ∈ T, ((N w : ℤ) : WithTop ℤ) ≤ order w (u - f w) := by
    intro w hw
    have hdiff_ev : (hM - q w).finitePart =ᶠ[𝓝[≠] w] h - (q w).finitePart := by
      filter_upwards [hM.eventually_ne_infty w, (q w).eventually_ne_infty w, hhM_ev w] with
        z hz1 hz2 hz3
      have hsub : (hM - q w) z = ((hM.finitePart z - (q w).finitePart z : ℂ) : OnePoint ℂ) :=
        sub_apply_of_eq_coe (coe_finitePart hz1).symm (coe_finitePart hz2).symm
      rw [finitePart_of_eq_coe hsub, Pi.sub_apply, hz3]
    have hpp_zero : TauCeti.meromorphicGerms.principalPart
        (TauCeti.meromorphicGerms.mk (h - (q w).finitePart)
          ((hh_mero w).sub (meromorphicAt_finitePart_complex (q w) w))) = 0 := by
      rw [meromorphicGerms_mk_sub (hh_mero w) (meromorphicAt_finitePart_complex (q w) w),
        map_sub, hh_pp w]
      simp [P, hw]
    have hord_diff_nonneg : 0 ≤ order w (hM - q w) := by
      rw [order_eq_root_meromorphicOrderAt, _root_.meromorphicOrderAt_congr hdiff_ev]
      exact (TauCeti.meromorphicGerms.principalPart_mk_eq_zero_iff _).mp hpp_zero
    have huf : u - f w = gM * (hM - q w) := by
      dsimp only [u, q]
      rw [mul_sub, mul_div_cancel₀ _ hgM_ne]
    rw [huf, (order w).map_mul, hgM_ord w]
    calc ((N w : ℤ) : WithTop ℤ) = ((N w : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ ((N w : ℤ) : WithTop ℤ) + order w (hM - q w) := add_le_add le_rfl hord_diff_nonneg
  refine ⟨u, fun z ↦ ?_, hsub_ge⟩
  by_cases hz : z ∈ T
  · have hu_eq : u = (u - f z) + f z := by ring
    rw [hu_eq]
    have hN0 : (0 : WithTop ℤ) ≤ ((N z : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (Int.natCast_nonneg (N z))
    exact order_nonneg_add (hN0.trans (hsub_ge z hz)) (hf z hz)
  · dsimp only [u]
    refine order_nonneg_mul (order_ofEntire_nonneg hg_diff z) ?_
    rw [order_eq_root_meromorphicOrderAt, _root_.meromorphicOrderAt_congr (hhM_ev z)]
    exact (hh_an z hz).meromorphicOrderAt_nonneg

/-- Global signed-divisor realization in `MeromorphicFunction ℂ` along a closed discrete set. -/
private lemma exists_meromorphic_order_eq {T : Set ℂ}
    (hT : ∀ R : ℝ, (Metric.closedBall (0 : ℂ) R ∩ T).Finite)
    (k : ℂ → ℤ) (hk : ∀ z ∉ T, k z = 0) :
    ∃ f : MeromorphicFunction ℂ, ∀ z : ℂ, order z f = (k z : WithTop ℤ) := by
  let D : Function.locallyFinsupp ℂ ℤ := mkLocallyFinsupp hT k hk
  obtain ⟨g, h, hg_diff, hh_diff, hg_ne, hh_ne, -, hg_div, hh_div, -, -, -⟩ :=
    Complex.exists_coprime_entire_divisor_eq D
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hh_an : AnalyticOnNhd ℂ h Set.univ := hh_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hg_fin : ∀ z : ℂ, _root_.meromorphicOrderAt g z ≠ ⊤ := fun z ↦
    hg_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hg_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  have hh_fin : ∀ z : ℂ, _root_.meromorphicOrderAt h z ≠ ⊤ := fun z ↦
    hh_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hh_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  refine ⟨ofEntire hg_diff / ofEntire hh_diff, fun z ↦ ?_⟩
  rw [AddValuation.map_div, order_ofEntire_eq, order_ofEntire_eq]
  have hg_ord : _root_.meromorphicOrderAt g z = ((D⁺ z : ℤ) : WithTop ℤ) := by
    have h1 : MeromorphicOn.divisor g Set.univ z = D⁺ z := by rw [hg_div]
    rw [hg_an.meromorphicOn.divisor_apply (mem_univ z)] at h1
    exact (WithTop.coe_untop₀_of_ne_top (hg_fin z)).symm.trans
      (congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) h1)
  have hh_ord : _root_.meromorphicOrderAt h z = ((D⁻ z : ℤ) : WithTop ℤ) := by
    have h1 : MeromorphicOn.divisor h Set.univ z = D⁻ z := by rw [hh_div]
    rw [hh_an.meromorphicOn.divisor_apply (mem_univ z)] at h1
    exact (WithTop.coe_untop₀_of_ne_top (hh_fin z)).symm.trans
      (congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) h1)
  rw [hg_ord, hh_ord]
  change (((D⁺ z - D⁻ z : ℤ) : WithTop ℤ)) = (k z : WithTop ℤ)
  congr 1
  exact posPart_sub_negPart (D z)

end GlobalInterpolation

/-! ### Congruence of matrix products and strip-orbit local germs -/

section StripGerms

private def CongrAt {m : ℕ} (w : ℂ) (N : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) : Prop :=
  ∀ i j, ((N : ℤ) : WithTop ℤ) ≤ order w (A i j - B i j)

private lemma congrAt_refl {m : ℕ} (w : ℂ) (N : ℕ)
    (A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) : CongrAt w N A A := fun i j ↦ by
  rw [sub_self, (order w).map_zero]; exact le_top

private lemma congrAt_mul {m : ℕ} {w : ℂ} {N : ℕ}
    {A₁ B₁ A₂ B₂ : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hA₁ : IsRegularAt w A₁) (hB₂ : IsRegularAt w B₂)
    (h1 : CongrAt w N A₁ B₁) (h2 : CongrAt w N A₂ B₂) :
    CongrAt w N (A₁ * A₂) (B₁ * B₂) := by
  intro i j
  have hsplit : (A₁ * A₂) i j - (B₁ * B₂) i j =
      (∑ k : Fin m, A₁ i k * (A₂ k j - B₂ k j)) +
        ∑ k : Fin m, (A₁ i k - B₁ i k) * B₂ k j := by
    simp only [Matrix.mul_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hsum1 : ((N : ℤ) : WithTop ℤ) ≤ order w (∑ k : Fin m, A₁ i k * (A₂ k j - B₂ k j)) := by
    refine AddValuation.map_le_sum (order w) fun k _ ↦ ?_
    rw [(order w).map_mul]
    calc ((N : ℤ) : WithTop ℤ) = 0 + ((N : ℤ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ order w (A₁ i k) + order w (A₂ k j - B₂ k j) := add_le_add (hA₁ i k) (h2 k j)
  have hsum2 : ((N : ℤ) : WithTop ℤ) ≤ order w (∑ k : Fin m, (A₁ i k - B₁ i k) * B₂ k j) := by
    refine AddValuation.map_le_sum (order w) fun k _ ↦ ?_
    rw [(order w).map_mul]
    calc ((N : ℤ) : WithTop ℤ) = ((N : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ order w (A₁ i k - B₁ i k) + order w (B₂ k j) := add_le_add (h1 i k) (hB₂ k j)
  exact (le_min hsum1 hsum2).trans ((order w).map_add _ _)

private lemma congrAt_list_prod {m : ℕ} {w : ℂ} {N : ℕ} :
    ∀ {L₁ L₂ : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ))},
      L₁.length = L₂.length →
      (∀ A ∈ L₁, IsRegularAt w A) →
      (∀ B ∈ L₂, IsRegularAt w B) →
      (∀ (k : ℕ) (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), CongrAt w N (L₁[k]'hk₁) (L₂[k]'hk₂)) →
      CongrAt w N L₁.prod L₂.prod
  | [], [], _, _, _, _ => by simpa using congrAt_refl w N 1
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | A :: L₁, B :: L₂, hlen, hreg₁, hreg₂, hpair => by
    simp only [List.prod_cons]
    have hlen' : L₁.length = L₂.length := by simpa using hlen
    have hreg₂_prod : IsRegularAt w L₂.prod := by
      have hsub : ∀ Y ∈ L₂, IsRegularAt w Y := fun Y hY ↦ hreg₂ Y (List.mem_cons_of_mem B hY)
      clear hpair hreg₁ hreg₂ hlen hlen' A B L₁
      induction L₂ with
      | nil => exact isRegularAt_one w
      | cons X Xs ih =>
        rw [List.prod_cons]
        exact isRegularAt_mul (hsub X List.mem_cons_self)
          (ih fun Y hY ↦ hsub Y (List.mem_cons_of_mem X hY))
    exact congrAt_mul (hreg₁ A List.mem_cons_self) hreg₂_prod
      (hpair 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (congrAt_list_prod hlen'
        (fun X hX ↦ hreg₁ X (List.mem_cons_of_mem A hX))
        (fun Y hY ↦ hreg₂ Y (List.mem_cons_of_mem B hY))
        (fun k hk₁ hk₂ ↦ hpair (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)))

private def shiftGL {m : ℕ} (c : ℂ)
    (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
  let φ : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) →+*
      Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix
  ⟨φ U.1, φ (U⁻¹).1,
    by rw [← map_mul, Units.mul_inv, map_one],
    by rw [← map_mul, Units.inv_mul, map_one]⟩

private lemma shiftGL_val {m : ℕ} (c : ℂ)
    (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    (shiftGL c U).1 =
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix U.1 := rfl

private lemma shiftGL_one {m : ℕ} (c : ℂ) :
    shiftGL c (1 : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) = 1 :=
  Units.ext (by simp [shiftGL_val])

private lemma shiftGL_mul {m : ℕ} (c : ℂ)
    (U V : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    shiftGL c (U * V) = shiftGL c U * shiftGL c V :=
  Units.ext (by simp [shiftGL_val, Units.val_mul, map_mul])

private lemma shiftGL_inv {m : ℕ} (c : ℂ)
    (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    shiftGL c U⁻¹ = (shiftGL c U)⁻¹ := by
  have h : (shiftGL c U) * (shiftGL c U⁻¹) = 1 := by
    rw [← shiftGL_mul, mul_inv_cancel, shiftGL_one]
  have h2 := congrArg (fun X ↦ (shiftGL c U)⁻¹ * X) h
  simpa [mul_assoc] using h2

private lemma shiftGL_add {m : ℕ} (c₁ c₂ : ℂ)
    (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    shiftGL c₁ (shiftGL c₂ U) = shiftGL (c₁ + c₂) U := by
  apply Units.ext
  apply Matrix.ext; intro i j
  change shiftAlgEquiv c₁ (shiftAlgEquiv c₂ (U.1 i j)) = shiftAlgEquiv (c₁ + c₂) (U.1 i j)
  exact shiftAlgEquiv_add_apply c₁ c₂ (U.1 i j)

private lemma shiftGL_zero {m : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    shiftGL 0 U = U := by
  apply Units.ext
  apply Matrix.ext; intro i j
  change shiftAlgEquiv 0 (U.1 i j) = U.1 i j
  simp

private def posGerm {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    ℕ → Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)
  | 0 => 1
  | k + 1 => shiftGL (-1) (posGerm Au k) * shiftGL (-1) Au⁻¹

private def negGerm {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) :
    ℕ → Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)
  | 0 => 1
  | r + 1 => shiftGL 1 (negGerm Au r) * Au

private def intGerm {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (n : ℤ) :
    Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
  if 0 ≤ n then posGerm Au n.toNat else negGerm Au (-n).toNat

private def stripGerm {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (w : ℂ) :
    Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
  intGerm Au ⌊w.re⌋

private lemma shiftGL_intGerm_step {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (n : ℤ) :
    shiftGL 1 (intGerm Au (n + 1)) * Au * (intGerm Au n)⁻¹ = 1 := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    simp only [intGerm, ite_eq_left hn, ite_eq_left hn1, hto, posGerm, shiftGL_mul, shiftGL_add,
      add_neg_cancel, shiftGL_zero]
    group
  · by_cases hn1 : 0 ≤ n + 1
    · have hneq : n = -1 := by omega
      subst hneq
      simp only [intGerm, show (-1 + 1 : ℤ) = 0 from rfl, le_refl, ↓reduceIte,
        show ¬ (0 : ℤ) ≤ -1 from by omega, Int.toNat_zero, show (-(-1 : ℤ)).toNat = 1 from rfl,
        posGerm, negGerm, shiftGL_one, one_mul, mul_inv_cancel]
    · have hto : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      simp only [intGerm, ite_eq_right hn, ite_eq_right hn1, hto, negGerm]
      group

private lemma shiftGL_stripGerm_step {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (w : ℂ) :
    shiftGL 1 (stripGerm Au (w + 1)) * Au * (stripGerm Au w)⁻¹ = 1 := by
  have hfl : ⌊(w + 1).re⌋ = ⌊w.re⌋ + 1 := by
    rw [Complex.add_re, Complex.one_re, Int.floor_add_one]
  simpa only [stripGerm, hfl] using shiftGL_intGerm_step Au ⌊w.re⌋

private lemma finite_closedBall_inter_not_isGLRegularAt {m : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (R : ℝ) :
    (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | ¬ IsGLRegularAt w U.1}).Finite := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hdet_ne : U.1.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det U.1).mp (Units.isUnit U)).ne_zero
  have hdet_fin : (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | order w U.1.det ≠ 0}).Finite := by
    have hcod := setOf_order_eq_zero_mem_codiscrete hdet_ne
    exact (hK.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ _) hcod)).subset fun w ⟨hwK, hw0⟩ ↦ ⟨hwK, hw0⟩
  have hentry_fin : ∀ p : Fin m × Fin m,
      (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | order w (U.1 p.1 p.2) < 0}).Finite := fun p ↦ by
    have hcod : {w : ℂ | U.1 p.1 p.2 w ≠ ∞} ∈ Filter.codiscrete ℂ :=
      eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr (U.1 p.1 p.2).eventually_ne_infty
    exact (hK.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ _) hcod)).subset
      fun w ⟨hwK, hwneg⟩ ↦ ⟨hwK, fun hne ↦ hne (order_neg_iff.mp hwneg)⟩
  have hunion : (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | order w U.1.det ≠ 0} ∪
      ⋃ p : Fin m × Fin m, Metric.closedBall (0 : ℂ) R ∩
        {w : ℂ | order w (U.1 p.1 p.2) < 0}).Finite :=
    hdet_fin.union (Set.finite_iUnion hentry_fin)
  refine hunion.subset fun w ⟨hwK, hnot⟩ ↦ ?_
  by_cases hdet0 : order w U.1.det = 0
  · right
    have hnot_reg : ¬ ∀ i j, 0 ≤ order w (U.1 i j) := fun hreg ↦
      hnot (isGLRegularAt_of_isRegularAt_of_order_det_eq_zero hreg hdet0)
    push Not at hnot_reg
    rcases hnot_reg with ⟨i, j, hij⟩
    exact Set.mem_iUnion.mpr ⟨(i, j), hwK, hij⟩
  · exact Or.inl ⟨hwK, hdet0⟩

private lemma finite_closedBall_inter_stripSing {m : ℕ}
    (Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (R : ℝ) :
    (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | ¬ IsGLRegularAt w (stripGerm Au w).1}).Finite := by
  let S : Finset ℤ := Finset.Icc (⌊-R⌋ - 1) (⌈R⌉ + 1)
  have hunion : (⋃ n ∈ (S : Set ℤ),
      Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | ¬ IsGLRegularAt w (intGerm Au n).1}).Finite :=
    S.finite_toSet.biUnion fun n _ ↦ finite_closedBall_inter_not_isGLRegularAt (intGerm Au n) R
  refine hunion.subset fun w ⟨hwK, hnot⟩ ↦ ?_
  have hnorm : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hwK
  have hre_abs : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hnorm
  have hlo : -R ≤ w.re := (abs_le.mp hre_abs).1
  have hhi : w.re ≤ R := (abs_le.mp hre_abs).2
  have hn_mem : ⌊w.re⌋ ∈ (S : Set ℤ) := by
    simp only [S, Finset.coe_Icc, Set.mem_Icc]
    have h1 : ⌊-R⌋ ≤ ⌊w.re⌋ := Int.floor_mono hlo
    have h2 : (⌊w.re⌋ : ℝ) ≤ (⌈R⌉ : ℝ) := (Int.floor_le w.re).trans (hhi.trans (Int.le_ceil R))
    have h2' : ⌊w.re⌋ ≤ ⌈R⌉ := by exact_mod_cast h2
    omega
  exact Set.mem_biUnion hn_mem ⟨hwK, hnot⟩

end StripGerms

/-! ### Global meromorphic gauge desingularization -/

section MainTheorem

private lemma isRegularAt_list_prod {m : ℕ} {w : ℂ}
    {L : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ))}
    (hL : ∀ A ∈ L, IsRegularAt w A) : IsRegularAt w L.prod := by
  induction L with
  | nil => exact isRegularAt_one w
  | cons A As ih =>
    rw [List.prod_cons]
    exact isRegularAt_mul (hL A List.mem_cons_self)
      (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

private lemma det_list_prod_eq_one {m : ℕ}
    {L : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ))}
    (hL : ∀ A ∈ L, A.det = 1) : L.prod.det = 1 := by
  induction L with
  | nil => simp
  | cons A As ih =>
    rw [List.prod_cons, Matrix.det_mul, hL A List.mem_cons_self,
      ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)), mul_one]

/-- **Global meromorphic gauge desingularization**: every invertible meromorphic matrix
$A \in \mathrm{GL}_m(\mathcal{M}(\mathbb{C}))$ is meromorphically gauge-equivalent to an entire
pointwise-invertible matrix $F : \mathbb{C} \to \mathrm{GL}_m(\mathbb{C})$. -/
theorem exists_gauge_entire_isUnit {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) (hA : IsUnit A) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ))
      (F : ℂ → Matrix (Fin m) (Fin m) ℂ)
      (hF : ∀ i j, Differentiable ℂ (fun z ↦ F z i j)),
      (∀ z : ℂ, IsUnit (F z)) ∧
        (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix P.1 *
          A * (P⁻¹).1 = ofEntireMatrix hF := by
  classical
  let Au : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) := hA.unit
  have hAu_val : Au.1 = A := hA.unit_spec
  let T : Set ℂ := {w : ℂ | ¬ IsGLRegularAt w (stripGerm Au w).1}
  have hT_fin : ∀ R : ℝ, (Metric.closedBall (0 : ℂ) R ∩ T).Finite :=
    finite_closedBall_inter_stripSing Au
  -- Choose local Smith + unitriangular factorization at every w ∈ ℂ
  have hloc : ∀ w : ℂ,
      ∃ (Lw : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ))
        (kw : Fin m → ℤ)
        (Ew : Fin (2 * m + 1) → Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)),
        IsGLRegularAt w Lw.1 ∧
        (∀ r, IsRegularAt w (Ew r)) ∧
        (∀ r, Even r.1 → IsUpperUnitriangular (Ew r)) ∧
        (∀ r, Odd r.1 → IsLowerUnitriangular (Ew r)) ∧
        (stripGerm Au w).1 = Lw.1 *
          Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i)) *
          (List.ofFn Ew).prod := by
    intro w
    obtain ⟨L₀, R₀, kw, hL₀, hR₀, hfac₀⟩ := exists_diag_factor_at w (stripGerm Au w)
    obtain ⟨dw, Ew, hdw_ord, hEw_reg, hEw_up, hEw_low, hR₀_eq⟩ :=
      exists_unitriangular_factor_at w R₀ hR₀
    have hD_gl : IsGLRegularAt w (Matrix.diagonal dw) := isGLRegularAt_diagonal hdw_ord
    rcases hD_gl with ⟨Du, hDueq, hDur, hDui⟩
    refine ⟨L₀ * Du, kw, Ew, isGLRegularAt_mul hL₀ ⟨Du, rfl, hDur, hDui⟩,
      hEw_reg, hEw_up, hEw_low, ?_⟩
    have hcomm : Matrix.diagonal (fun i ↦
          (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i)) *
        Matrix.diagonal dw =
        Matrix.diagonal dw *
          Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i)) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    rw [hfac₀, hR₀_eq, Units.val_mul, hDueq]
    calc L₀.1 * Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i)) *
            (Matrix.diagonal dw * (List.ofFn Ew).prod)
        = L₀.1 * (Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i)) *
            Matrix.diagonal dw) * (List.ofFn Ew).prod := by simp only [Matrix.mul_assoc]
      _ = L₀.1 * (Matrix.diagonal dw * Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i))) *
            (List.ofFn Ew).prod := by rw [hcomm]
      _ = L₀.1 * Matrix.diagonal dw * Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (kw i)) *
            (List.ofFn Ew).prod := by simp only [Matrix.mul_assoc]
  choose Lw kw Ew hLw_gl hEw_reg hEw_up hEw_low hstrip_eq using hloc
  -- Global diagonal matrix D realizing order kw w i at each w ∈ T and 0 off T
  have hd_ex : ∀ i : Fin m, ∃ d : MeromorphicFunction ℂ,
      ∀ z : ℂ, order z d = ((if z ∈ T then kw z i else 0 : ℤ) : WithTop ℤ) := fun i ↦
    exists_meromorphic_order_eq hT_fin (fun z ↦ if z ∈ T then kw z i else 0)
      (fun z hz ↦ by simp [hz])
  choose dglob hdglob_ord using hd_ex
  have hdglob_ne : ∀ i : Fin m, dglob i ≠ 0 := fun i h0 ↦ by
    have h := hdglob_ord i 0
    rw [h0, (order 0).map_zero] at h
    exact WithTop.top_ne_coe h
  -- Jet order N w ≥ 2 * max |kw w i| + 1 at w ∈ T, 0 off T
  let N : ℂ → ℕ := fun w ↦
    if w ∈ T then 2 * (Finset.univ.sup fun i : Fin m ↦ (kw w i).natAbs) + 1 else 0
  have hN_off : ∀ z ∉ T, N z = 0 := fun z hz ↦ by simp [N, hz]
  -- Global entire unitriangular matrices Eglob r interpolating Ew w r to order N w at all w ∈ T
  have hEglob_ex : ∀ r : Fin (2 * m + 1),
      ∃ E : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ),
        (∀ z : ℂ, IsRegularAt z E) ∧
        (Even r.1 → IsUpperUnitriangular E) ∧
        (Odd r.1 → IsLowerUnitriangular E) ∧
        (∀ w ∈ T, CongrAt w (N w) E (Ew w r)) := by
    intro r
    have hentry : ∀ i j : Fin m, ∃ u : MeromorphicFunction ℂ,
        (∀ z : ℂ, 0 ≤ order z u) ∧
        (i = j → u = 1) ∧
        (Even r.1 → j < i → u = 0) ∧
        (Odd r.1 → i < j → u = 0) ∧
        (∀ w ∈ T, ((N w : ℤ) : WithTop ℤ) ≤ order w (u - Ew w r i j)) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        refine ⟨1, fun z ↦ by simp, fun _ ↦ rfl, fun _ h ↦ False.elim (lt_irrefl _ h),
          fun _ h ↦ False.elim (lt_irrefl _ h), fun w _ ↦ ?_⟩
        have hdiag1 : Ew w r i i = 1 := by
          rcases Nat.even_or_odd r.1 with hev | hodd
          · exact (hEw_up w r hev).1 i
          · exact (hEw_low w r hodd).1 i
        rw [hdiag1, sub_self, (order w).map_zero]; exact le_top
      · by_cases hzero : (Even r.1 ∧ j < i) ∨ (Odd r.1 ∧ i < j)
        · refine ⟨0, fun z ↦ by simp, fun h ↦ absurd h hij, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
            fun w _ ↦ ?_⟩
          have hew0 : Ew w r i j = 0 := by
            rcases hzero with ⟨hev, hlt⟩ | ⟨hodd, hlt⟩
            · exact (hEw_up w r hev).2 i j hlt
            · exact (hEw_low w r hodd).2 i j hlt
          rw [hew0, sub_self, (order w).map_zero]; exact le_top
        · obtain ⟨u, hu_reg, hu_sub⟩ := exists_entire_order_sub_ge hT_fin N hN_off
            (fun w ↦ Ew w r i j) (fun w _ ↦ hEw_reg w r i j)
          refine ⟨u, hu_reg, fun h ↦ absurd h hij,
            fun hev hlt ↦ False.elim (hzero (Or.inl ⟨hev, hlt⟩)),
            fun hodd hlt ↦ False.elim (hzero (Or.inr ⟨hodd, hlt⟩)), hu_sub⟩
    choose u hu_reg hu_diag hu_up hu_low hu_sub using hentry
    refine ⟨Matrix.of u, fun z i j ↦ hu_reg i j z,
      fun hev ↦ ⟨fun i ↦ hu_diag i i rfl, fun i j hij ↦ hu_up i j hev hij⟩,
      fun hodd ↦ ⟨fun i ↦ hu_diag i i rfl, fun i j hij ↦ hu_low i j hodd hij⟩,
      fun w hw i j ↦ hu_sub i j w hw⟩
  choose Eglob hEglob_reg hEglob_up hEglob_low hEglob_congr using hEglob_ex
  have hEglob_det : ∀ r : Fin (2 * m + 1), (Eglob r).det = 1 := fun r ↦ by
    rcases Nat.even_or_odd r.1 with hev | hodd
    · rw [Matrix.det_of_isUpperTriangular (fun i j h ↦ (hEglob_up r hev).2 i j h)]
      exact Finset.prod_eq_one fun i _ ↦ (hEglob_up r hev).1 i
    · rw [Matrix.det_of_isLowerTriangular (Eglob r) (fun i j h ↦ (hEglob_low r hodd).2 i j h)]
      exact Finset.prod_eq_one fun i _ ↦ (hEglob_low r hodd).1 i
  have hEglob_prod_det : (List.ofFn Eglob).prod.det = 1 :=
    det_list_prod_eq_one fun X hX ↦ by
      rw [List.mem_ofFn] at hX
      rcases hX with ⟨r, rfl⟩
      exact hEglob_det r
  have hEglob_prod_gl : ∀ z : ℂ, IsGLRegularAt z (List.ofFn Eglob).prod := fun z ↦
    isGLRegularAt_of_isRegularAt_of_order_det_eq_zero
      (isRegularAt_list_prod fun X hX ↦ by
        rw [List.mem_ofFn] at hX; rcases hX with ⟨r, rfl⟩; exact hEglob_reg r z)
      (by rw [hEglob_prod_det, (order z).map_one])
  -- Assemble global gauge matrix P = Dglob * (List.ofFn Eglob).prod
  let Dglob : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := Matrix.diagonal dglob
  have hDglob_unit : IsUnit Dglob := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdglob_ne i)
  have hEglob_unit : IsUnit (List.ofFn Eglob).prod := by
    rw [Matrix.isUnit_iff_isUnit_det, hEglob_prod_det]
    exact isUnit_one
  let P : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
    hDglob_unit.unit * hEglob_unit.unit
  have hP_val : P.1 = Dglob * (List.ofFn Eglob).prod := by
    simp [P]
  -- Key local property: P * (stripGerm Au w)⁻¹ is GL-regular at EVERY w ∈ ℂ
  have hP_strip_gl : ∀ w : ℂ, IsGLRegularAt w (P * (stripGerm Au w)⁻¹).1 := by
    intro w
    by_cases hwT : w ∈ T
    · -- Local factorization at w ∈ T
      let πw : MeromorphicFunction ℂ := planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w
      have hπw_ord : order w πw = ((1 : ℤ) : WithTop ℤ) := by
        simpa [πw] using order_planeCoordinate_sub_algebraMap w w
      have hπw_ne : πw ≠ 0 := planeCoordinate_sub_algebraMap_ne_zero w
      let Dw : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
        Matrix.diagonal (fun i ↦ πw ^ (kw w i))
      let Dwinv : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
        Matrix.diagonal (fun i ↦ πw ^ (-(kw w i)))
      let Δw : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
        Matrix.diagonal (fun i ↦ dglob i * πw ^ (-(kw w i)))
      have hΔw_gl : IsGLRegularAt w Δw := by
        refine isGLRegularAt_diagonal fun i ↦ ?_
        rw [(order w).map_mul, hdglob_ord i w, ite_eq_left hwT, order_zpow w hπw_ord, mul_one]
        change ((kw w i : WithTop ℤ) + ((-(kw w i) : ℤ) : WithTop ℤ)) = 0
        rw [← WithTop.coe_add, add_neg_cancel]; rfl
      have hDglob_eq : Dglob = Δw * Dw := by
        dsimp only [Dglob, Δw, Dw]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        rw [mul_assoc, ← zpow_add₀ hπw_ne, neg_add_cancel, zpow_zero, mul_one]
      have hDw_inv : Dw * Dwinv = 1 := by
        dsimp only [Dw, Dwinv]
        rw [Matrix.diagonal_mul_diagonal]
        apply Matrix.ext; intro i j
        by_cases h : i = j
        · subst h
          rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← zpow_add₀ hπw_ne, add_neg_cancel,
            zpow_zero]
        · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      have hEw_det : ∀ r : Fin (2 * m + 1), (Ew w r).det = 1 := fun r ↦ by
        rcases Nat.even_or_odd r.1 with hev | hodd
        · rw [Matrix.det_of_isUpperTriangular (fun i j h ↦ (hEw_up w r hev).2 i j h)]
          exact Finset.prod_eq_one fun i _ ↦ (hEw_up w r hev).1 i
        · rw [Matrix.det_of_isLowerTriangular (Ew w r) (fun i j h ↦ (hEw_low w r hodd).2 i j h)]
          exact Finset.prod_eq_one fun i _ ↦ (hEw_low w r hodd).1 i
      have hEw_prod_det : (List.ofFn (Ew w)).prod.det = 1 :=
        det_list_prod_eq_one fun X hX ↦ by
          rw [List.mem_ofFn] at hX; rcases hX with ⟨r, rfl⟩; exact hEw_det r
      have hEw_prod_gl : IsGLRegularAt w (List.ofFn (Ew w)).prod :=
        isGLRegularAt_of_isRegularAt_of_order_det_eq_zero
          (isRegularAt_list_prod fun X hX ↦ by
            rw [List.mem_ofFn] at hX; rcases hX with ⟨r, rfl⟩; exact hEw_reg w r)
          (by rw [hEw_prod_det, (order w).map_one])
      rcases hEw_prod_gl with ⟨Ewu, hEwueq, hEwureg, hEwuinvreg⟩
      have hQ_congr_prod : CongrAt w (N w) (List.ofFn Eglob).prod (List.ofFn (Ew w)).prod := by
        refine congrAt_list_prod (by simp)
          (fun X hX ↦ by rw [List.mem_ofFn] at hX; rcases hX with ⟨r, rfl⟩; exact hEglob_reg r w)
          (fun Y hY ↦ by rw [List.mem_ofFn] at hY; rcases hY with ⟨r, rfl⟩; exact hEw_reg w r)
          (fun k hk₁ hk₂ ↦ ?_)
        have hk : k < 2 * m + 1 := by simpa using hk₁
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact hEglob_congr ⟨k, hk⟩ w hwT
      let Q : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
        (List.ofFn Eglob).prod * (Ewu⁻¹).1
      have hQ_congr_one : CongrAt w (N w) Q 1 := by
        have h1 : (List.ofFn (Ew w)).prod * (Ewu⁻¹).1 = 1 := by
          rw [← hEwueq, Units.mul_inv]
        rw [← h1]
        exact congrAt_mul
          (isRegularAt_list_prod fun X hX ↦ by
            rw [List.mem_ofFn] at hX; rcases hX with ⟨r, rfl⟩; exact hEglob_reg r w)
          hEwuinvreg hQ_congr_prod (congrAt_refl w (N w) (Ewu⁻¹).1)
      have hQ_det : Q.det = 1 := by
        have hinv_det : (Ewu⁻¹).1.det = 1 := by
          have hmul : Ewu.1.det * (Ewu⁻¹).1.det = 1 := by
            rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
          rw [hEwueq, hEw_prod_det, one_mul] at hmul
          exact hmul
        rw [Matrix.det_mul, hEglob_prod_det, hinv_det, mul_one]
      let Cw : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := Dw * Q * Dwinv
      have hCw_reg : IsRegularAt w Cw := fun i j ↦ by
        simp only [Cw, Dw, Dwinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hij : i = j
        · subst hij
          rw [mul_assoc, mul_comm (Q i i), ← mul_assoc, ← zpow_add₀ hπw_ne, add_neg_cancel,
            zpow_zero, one_mul]
          have hq1 : ((N w : ℤ) : WithTop ℤ) ≤ order w (Q i i - 1) := by
            simpa using hQ_congr_one i i
          have h0N : (0 : WithTop ℤ) ≤ ((N w : ℤ) : WithTop ℤ) :=
            WithTop.coe_le_coe.mpr (Int.natCast_nonneg (N w))
          rw [show Q i i = (Q i i - 1) + 1 by ring]
          exact order_nonneg_add (h0N.trans hq1) (by simp)
        · have hq0 : ((N w : ℤ) : WithTop ℤ) ≤ order w (Q i j) := by
            simpa [Matrix.one_apply_ne hij] using hQ_congr_one i j
          rw [mul_assoc, mul_comm (Q i j), ← mul_assoc, ← zpow_add₀ hπw_ne, (order w).map_mul,
            order_zpow w hπw_ord, mul_one]
          have hsup_i : (kw w i).natAbs ≤ Finset.univ.sup (fun r : Fin m ↦ (kw w r).natAbs) :=
            Finset.le_sup (f := fun r : Fin m ↦ (kw w r).natAbs) (Finset.mem_univ i)
          have hsup_j : (kw w j).natAbs ≤ Finset.univ.sup (fun r : Fin m ↦ (kw w r).natAbs) :=
            Finset.le_sup (f := fun r : Fin m ↦ (kw w r).natAbs) (Finset.mem_univ j)
          have hnonneg_z : (0 : ℤ) ≤ (kw w i + -(kw w j)) + (N w : ℤ) := by
            have hN_eq : (N w : ℤ) =
                2 * ((Finset.univ.sup fun r : Fin m ↦ (kw w r).natAbs : ℕ) : ℤ) + 1 := by
              simp [N, hwT]
            omega
          calc (0 : WithTop ℤ) ≤ (((kw w i + -(kw w j)) + (N w : ℤ) : ℤ) : WithTop ℤ) :=
                WithTop.coe_le_coe.mpr hnonneg_z
            _ = ((kw w i + -(kw w j) : ℤ) : WithTop ℤ) + ((N w : ℤ) : WithTop ℤ) :=
                WithTop.coe_add _ _
            _ ≤ ((kw w i + -(kw w j) : ℤ) : WithTop ℤ) + order w (Q i j) :=
                add_le_add le_rfl hq0
      have hCw_det : Cw.det = 1 := by
        dsimp only [Cw]
        rw [Matrix.det_mul, Matrix.det_mul, mul_comm Dw.det, mul_assoc, ← Matrix.det_mul,
          hDw_inv, Matrix.det_one, hQ_det, mul_one]
      have hCw_gl : IsGLRegularAt w Cw :=
        isGLRegularAt_of_isRegularAt_of_order_det_eq_zero hCw_reg
          (by rw [hCw_det, (order w).map_one])
      have hfactor_eq : (P * (stripGerm Au w)⁻¹).1 = Δw * Cw * ((Lw w)⁻¹).1 := by
        have hstrip_inv : ((stripGerm Au w)⁻¹).1 = (Ewu⁻¹).1 * Dwinv * ((Lw w)⁻¹).1 := by
          have hmul : (stripGerm Au w).1 * ((Ewu⁻¹).1 * Dwinv * ((Lw w)⁻¹).1) = 1 := by
            rw [hstrip_eq w, ← hEwueq]
            calc (Lw w).1 * Dw * Ewu.1 * ((Ewu⁻¹).1 * Dwinv * ((Lw w)⁻¹).1)
                = (Lw w).1 * Dw * (Ewu.1 * (Ewu⁻¹).1) * Dwinv * ((Lw w)⁻¹).1 := by
                    simp only [Matrix.mul_assoc]
              _ = (Lw w).1 * (Dw * Dwinv) * ((Lw w)⁻¹).1 := by
                    rw [Units.mul_inv, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
              _ = (Lw w).1 * ((Lw w)⁻¹).1 := by rw [hDw_inv, Matrix.mul_one]
              _ = 1 := Units.mul_inv (Lw w)
          calc ((stripGerm Au w)⁻¹).1 = ((stripGerm Au w)⁻¹).1 * 1 := (Matrix.mul_one _).symm
            _ = ((stripGerm Au w)⁻¹).1 * ((stripGerm Au w).1 *
                  ((Ewu⁻¹).1 * Dwinv * ((Lw w)⁻¹).1)) := by rw [hmul]
            _ = (((stripGerm Au w)⁻¹ * stripGerm Au w).1) *
                  ((Ewu⁻¹).1 * Dwinv * ((Lw w)⁻¹).1) := by
                    rw [Units.val_mul]
                    simp only [Matrix.mul_assoc]
            _ = (Ewu⁻¹).1 * Dwinv * ((Lw w)⁻¹).1 := by
                  rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
        rw [Units.val_mul, hP_val, hDglob_eq, hstrip_inv]
        simp only [Cw, Q, Matrix.mul_assoc]
      rw [hfactor_eq]
      exact isGLRegularAt_mul (isGLRegularAt_mul hΔw_gl hCw_gl) (isGLRegularAt_inv (hLw_gl w))
    · -- Off T: stripGerm Au w, Dglob, and Eglob are all GL-regular at w
      have hstrip_gl : IsGLRegularAt w (stripGerm Au w).1 := not_not.mp hwT
      have hDglob_gl : IsGLRegularAt w Dglob :=
        isGLRegularAt_diagonal fun i ↦ by rw [hdglob_ord i w, ite_eq_right hwT]; rfl
      rw [Units.val_mul, hP_val]
      exact isGLRegularAt_mul (isGLRegularAt_mul hDglob_gl (hEglob_prod_gl w))
        (isGLRegularAt_inv hstrip_gl)
  -- Deduce B = T₁(P) * A * P⁻¹ is GL-regular at every z ∈ ℂ
  let B : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
    shiftGL 1 P * Au * P⁻¹
  have hB_gl : ∀ z : ℂ, IsGLRegularAt z B.1 := fun z ↦ by
    have hB_factor : B = shiftGL 1 (P * (stripGerm Au (z + 1))⁻¹) *
        (shiftGL 1 (stripGerm Au (z + 1)) * Au * (stripGerm Au z)⁻¹) *
        (P * (stripGerm Au z)⁻¹)⁻¹ := by
      rw [shiftGL_mul, shiftGL_inv, mul_inv_rev, inv_inv]
      dsimp only [B]
      group
    rw [hB_factor, shiftGL_stripGerm_step Au z, mul_one, Units.val_mul]
    refine isGLRegularAt_mul ?_ (isGLRegularAt_inv (hP_strip_gl z))
    rw [shiftGL_val, isGLRegularAt_shiftAlgEquiv]
    exact hP_strip_gl (z + 1)
  have hB_reg : ∀ z : ℂ, IsRegularAt z B.1 := fun z ↦ by
    rcases hB_gl z with ⟨V, hVeq, hVr, _⟩; rwa [← hVeq]
  have hBi_reg : ∀ z : ℂ, IsRegularAt z (B⁻¹).1 := fun z ↦ by
    rcases isGLRegularAt_inv (hB_gl z) with ⟨V, hVeq, hVr, _⟩; rwa [← hVeq]
  let F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Matrix.of fun i j ↦ (B.1 i j).finitePart z
  let G : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Matrix.of fun i j ↦ ((B⁻¹).1 i j).finitePart z
  have hF_diff : ∀ i j, Differentiable ℂ (fun z ↦ F z i j) := fun i j ↦
    differentiable_finitePart_of_forall_order_nonneg (fun z ↦ hB_reg z i j)
  have hG_diff : ∀ i j, Differentiable ℂ (fun z ↦ G z i j) := fun i j ↦
    differentiable_finitePart_of_forall_order_nonneg (fun z ↦ hBi_reg z i j)
  have hF_eq : ofEntireMatrix hF_diff = B.1 := by
    apply Matrix.ext; intro i j
    exact ofEntire_finitePart (fun z ↦ hB_reg z i j)
  have hG_eq : ofEntireMatrix hG_diff = (B⁻¹).1 := by
    apply Matrix.ext; intro i j
    exact ofEntire_finitePart (fun z ↦ hBi_reg z i j)
  have hFG : ∀ z : ℂ, F z * G z = 1 := fun z ↦ by
    have hmul : ofEntireMatrix hF_diff * ofEntireMatrix hG_diff = 1 := by
      rw [hF_eq, hG_eq, Units.mul_inv]
    rw [ofEntireMatrix_mul] at hmul
    apply Matrix.ext; intro i j
    have he := congrArg (fun M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ↦ M i j z) hmul
    rw [ofEntireMatrix_apply] at he
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq] at he
      rw [Matrix.one_apply_eq]
      exact OnePoint.coe_injective (by simpa using he)
    · rw [Matrix.one_apply_ne hij] at he
      rw [Matrix.one_apply_ne hij]
      exact OnePoint.coe_injective (by simpa using he)
  have hGF : ∀ z : ℂ, G z * F z = 1 := fun z ↦ by
    have hmul : ofEntireMatrix hG_diff * ofEntireMatrix hF_diff = 1 := by
      rw [hG_eq, hF_eq, Units.inv_mul]
    rw [ofEntireMatrix_mul] at hmul
    apply Matrix.ext; intro i j
    have he := congrArg (fun M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ↦ M i j z) hmul
    rw [ofEntireMatrix_apply] at he
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq] at he
      rw [Matrix.one_apply_eq]
      exact OnePoint.coe_injective (by simpa using he)
    · rw [Matrix.one_apply_ne hij] at he
      rw [Matrix.one_apply_ne hij]
      exact OnePoint.coe_injective (by simpa using he)
  refine ⟨P, F, hF_diff, fun z ↦ Units.isUnit ⟨F z, G z, hFG z, hGF z⟩, ?_⟩
  rw [hF_eq]
  change (shiftGL 1 P).1 * A * (P⁻¹).1 = (shiftGL 1 P * Au * P⁻¹).1
  rw [Units.val_mul, Units.val_mul, hAu_val]

end MainTheorem

end TauCeti.RiemannSurface.MeromorphicFunction
