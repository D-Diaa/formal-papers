module

public import PaperLib.Probability.JumpDirichletHeatKernel.CaccioppoliTools
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpEnergyApprox
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormDensity
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpUltraBound
public import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalPairBounds

/-!
# Bounded Elliptic Weak Equation for the Dirichlet Semigroup

Establishes the bounded elliptic weak equation satisfied by $u = T_t^D f$ ($t > 0$) on any
open domain $D \subseteq \mathbb{R}^d$, embeds cutoff compositions of bounded energy functions
into `dirichletFormSpace hadm D`, and provides helper bounds for `EllipticCaccioppoli`.

## Main declarations

* `ProbabilityTheory.mem_dirichletFormSpace_of_ball_support`: every $L^2(\mathbb{R}^d) \cap
  \mathcal{F}(\mathbb{R}^d)$ function supported a.e. inside a ball $B \subseteq D$ belongs to
  `dirichletFormSpace hadm D`.
* `ProbabilityTheory.IsEllipticWeakSol`: bounded weak elliptic equation predicate on $D$.
* `ProbabilityTheory.exists_dirichletSemigroup_isEllipticWeakSol`: $T_t^D f$ admits bounded
  representatives $(u_{\mathrm{fn}}, g_{\mathrm{fn}})$ satisfying `IsEllipticWeakSol`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Embedding Ball-Supported Functions into `dirichletFormSpace` -/

section BallSupportEmbedding

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Any $u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ vanishing a.e. outside an open
ball $B(y_0, r) \subseteq D$ ($r > 0$) embeds into `dirichletFormSpace hadm D`. -/
theorem mem_dirichletFormSpace_of_ball_support (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball y₀ r ⊆ D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_l2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu_zero : ∀ᵐ x ∂volume, x ∉ Metric.ball y₀ r → u x = 0) :
    toJumpEnergySpace hadm hu_l2 hu_dom ∈ dirichletFormSpace hadm D := by
  rw [mem_dirichletFormSpace_iff_mem_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, g, hg_supp, hg_lip, hg_sub, hg_dom, hg_l2_err, hg_E_err⟩ :=
    exists_lipschitz_hasCompactSupport_tsupport_subset_ball_l2_and_dirichlet_sub_le hadm hr
      hu_l2 hu_dom hu_zero (by positivity : 0 < ε ^ 2 / 4)
  let hg_l2 : MemLp g 2 volume := hg_lip.continuous.memLp_of_hasCompactSupport hg_supp
  let zg : jumpEnergySpace d β α ψ κ := toJumpEnergySpace hadm hg_l2 hg_dom
  have hzg_mem : zg ∈ (dirichletCoreSpace hadm D : Set (jumpEnergySpace d β α ψ κ)) :=
    ⟨K, g, hg_supp, hg_lip, hg_sub.trans hball, rfl⟩
  refine ⟨zg, hzg_mem, ?_⟩
  rw [dist_eq_norm]
  have hsub_l2 : MemLp (fun x ↦ u x - g x) 2 volume := hu_l2.sub hg_l2
  have hsub_dom : (fun x ↦ u x - g x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu_dom hg_dom
  have hdiff_eq : toJumpEnergySpace hadm hu_l2 hu_dom - zg =
      toJumpEnergySpace hadm hsub_l2 hsub_dom := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · apply Lp.ext
      filter_upwards [Lp.coeFn_sub (hu_l2.toLp u) (hg_l2.toLp g), MemLp.coeFn_toLp hu_l2,
        MemLp.coeFn_toLp hg_l2, MemLp.coeFn_toLp hsub_l2] with x hs h1 h2 h12
      change ((hu_l2.toLp u - hg_l2.toLp g : Lp ℝ 2 volume) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
        (hsub_l2.toLp (fun x ↦ u x - g x) : EuclideanSpace ℝ (Fin d) → ℝ) x
      rw [hs, Pi.sub_apply, h1, h2, h12]
    · apply Lp.ext
      filter_upwards [Lp.coeFn_sub
          ((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp (fun q ↦ u q.1 - u q.2))
          ((memLp_jumpProdMeasure_of_mem_domain hadm hg_dom).1.toLp (fun q ↦ g q.1 - g q.2)),
        MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1,
        MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hg_dom).1,
        MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hsub_dom).1]
        with q hs h1 h2 h12
      change (((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
            (fun q ↦ u q.1 - u q.2) -
          (memLp_jumpProdMeasure_of_mem_domain hadm hg_dom).1.toLp
            (fun q ↦ g q.1 - g q.2) : Lp ℝ 2 (jumpProdMeasure β α ψ κ)) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) q =
        ((memLp_jumpProdMeasure_of_mem_domain hadm hsub_dom).1.toLp
          (fun q ↦ (u q.1 - g q.1) - (u q.2 - g q.2)) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) q
      rw [hs, Pi.sub_apply, h1, h2, h12]; ring
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [hdiff_eq, toJumpEnergySpace_norm_sq]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  linarith

/-- Product of a compactly supported Lipschitz cutoff $\eta$ on $B(x_0, \rho)$ and a Lipschitz
composition $F \circ u$ for $u \in \mathcal{F}(\mathbb{R}^d)$ with $|u| \le M_u$ belongs to
$L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ and vanishes outside $B(x_0, \rho)$. -/
lemma cutoff_comp_mem_domain_of_bounded (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (_hρ : 0 < ρ)
    {L_η : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_lip : LipschitzWith L_η η) (hη_bd : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_zero : ∀ x, x ∉ Metric.ball x₀ ρ → η x = 0)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {M_u : ℝ} (_hMu : 0 ≤ M_u)
    (hu_bd : ∀ x, |u x| ≤ M_u)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {F : ℝ → ℝ} {L_F M_F : ℝ} (_hLF : 0 ≤ L_F) (_hMF : 0 ≤ M_F)
    (hF_meas : Measurable F)
    (hF_lip : ∀ a ∈ Icc (-M_u) M_u, ∀ b ∈ Icc (-M_u) M_u, |F a - F b| ≤ L_F * |a - b|)
    (hF_bd : ∀ a ∈ Icc (-M_u) M_u, |F a| ≤ M_F) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * F (u x)
    MemLp φ 2 volume ∧
      φ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∀ x, x ∉ Metric.ball x₀ ρ → φ x = 0) := by
  intro φ
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hu_mem : ∀ x, u x ∈ Icc (-M_u) M_u := fun x ↦ abs_le.mp (hu_bd x)
  have hφ_m : Measurable φ := hη_lip.continuous.measurable.mul (hF_meas.comp hu_dom.1)
  have hφ_zero : ∀ x, x ∉ Metric.ball x₀ ρ → φ x = 0 := fun x hx ↦ by
    dsimp only [φ]; rw [hη_zero x hx, zero_mul]
  have hφ_bd : ∀ x, |φ x| ≤ M_F := fun x ↦ by
    dsimp only [φ]
    rw [abs_mul, abs_of_nonneg (hη_bd x).1]
    exact (mul_le_mul_of_nonneg_right (hη_bd x).2 (abs_nonneg _)).trans
      ((one_mul _).le.trans (hF_bd _ (hu_mem x)))
  have hB_fin : volume (Metric.ball x₀ ρ) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hφ_sq : Integrable (fun x ↦ φ x ^ 2) volume := by
    rw [← integrableOn_univ, show (fun x ↦ φ x ^ 2) =
        (Metric.ball x₀ ρ).indicator (fun x ↦ φ x ^ 2) from funext fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ ρ
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hφ_zero x hx, zero_pow two_ne_zero]]
    rw [integrableOn_univ, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    refine (integrableOn_const hB_fin (C := M_F ^ 2)).mono'
      (hφ_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (φ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd x) 2
  have hφ_l2 : MemLp φ 2 volume :=
    (memLp_two_iff_integrable_sq hφ_m.aestronglyMeasurable).mpr hφ_sq
  have hcut_dom := cutoff_mem_dirichletDomain_univ hadm hη_lip hη_bd hη_zero
  have hφ_dom : φ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    refine ⟨hφ_m, ?_⟩
    have hdom_rhs : IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (2 * L_F ^ 2) * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
          (2 * M_F ^ 2) * ((η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (Set.univ ×ˢ Set.univ) (volume.prod volume) :=
      (hu_dom.2.const_mul _).add (hcut_dom.2.const_mul _)
    refine hdom_rhs.mono'
      ((((hφ_m.comp measurable_fst).sub
        (hφ_m.comp measurable_snd)).pow_const 2).mul hJ_meas).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hJ := hJ_nn q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
    have hdiff : |φ q.1 - φ q.2| ≤ L_F * |u q.1 - u q.2| + M_F * |η q.1 - η q.2| := by
      have hid : φ q.1 - φ q.2 = η q.1 * (F (u q.1) - F (u q.2)) +
          (η q.1 - η q.2) * F (u q.2) := by dsimp only [φ]; ring
      rw [hid]
      have h1 : |η q.1 * (F (u q.1) - F (u q.2))| ≤ L_F * |u q.1 - u q.2| := by
        rw [abs_mul, abs_of_nonneg (hη_bd q.1).1]
        exact (mul_le_mul_of_nonneg_right (hη_bd q.1).2 (abs_nonneg _)).trans
          ((one_mul _).le.trans (hF_lip _ (hu_mem q.1) _ (hu_mem q.2)))
      have h2 : |(η q.1 - η q.2) * F (u q.2)| ≤ M_F * |η q.1 - η q.2| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hF_bd _ (hu_mem q.2)) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hsq : (φ q.1 - φ q.2) ^ 2 ≤
        2 * L_F ^ 2 * (u q.1 - u q.2) ^ 2 + 2 * M_F ^ 2 * (η q.1 - η q.2) ^ 2 := by
      have hsq1 : (φ q.1 - φ q.2) ^ 2 ≤
          (L_F * |u q.1 - u q.2| + M_F * |η q.1 - η q.2|) ^ 2 := by
        rw [← sq_abs (φ q.1 - φ q.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have hsq2 : (L_F * |u q.1 - u q.2| + M_F * |η q.1 - η q.2|) ^ 2 ≤
          2 * (L_F * |u q.1 - u q.2|) ^ 2 + 2 * (M_F * |η q.1 - η q.2|) ^ 2 := by
        nlinarith [sq_nonneg (L_F * |u q.1 - u q.2| - M_F * |η q.1 - η q.2|)]
      rw [mul_pow, sq_abs] at hsq2
      rw [mul_pow, sq_abs] at hsq2
      linarith
    calc (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ≤ (2 * L_F ^ 2 * (u q.1 - u q.2) ^ 2 + 2 * M_F ^ 2 * (η q.1 - η q.2) ^ 2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 := mul_le_mul_of_nonneg_right hsq hJ
      _ = _ := by ring
  exact ⟨hφ_l2, hφ_dom, hφ_zero⟩

end BallSupportEmbedding

/-! ### 2. Bounded Elliptic Weak Equation for `dirichletSemigroup` -/

section EllipticWeakEquation

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Bounded elliptic weak solution predicate: $u \in \mathcal{F}(\mathbb{R}^d)$ with global
$L^\infty$ bound $M_u$, measurable RHS $g$ with global $L^\infty$ bound $M_g$, satisfying
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, u) = \int w\,g$ for every ball-supported test
function $w$ in $D$. -/
structure IsEllipticWeakSol (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (u g : EuclideanSpace ℝ (Fin d) → ℝ) (M_u M_g : ℝ) : Prop where
  u_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ
  g_meas : Measurable g
  M_u_nonneg : 0 ≤ M_u
  M_g_nonneg : 0 ≤ M_g
  u_bound : ∀ x, |u x| ≤ M_u
  g_bound : ∀ x, |g x| ≤ M_g
  weak_eq : ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ},
    0 < r → Metric.ball x₀ r ⊆ D →
    ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp w 2 volume →
      w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      (∀ x, x ∉ Metric.ball x₀ r → w x = 0) →
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w u =
        ∫ x, w x * g x

private lemma abstract_op_half_generator_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hT : ∀ s x, T.op s x = S.realOperator s x)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    {t : ℝ} (ht : 0 < t) (f : H)
    (hmem₁ : T.op (t / 2) f ∈ A.domain)
    (hnorm₁ : ‖A ⟨T.op (t / 2) f, hmem₁⟩‖ ≤ (t / 2)⁻¹ * ‖f‖) :
    ∃ (h_src : H) (hmem_u : T.op t f ∈ A.domain),
      ‖h_src‖ ≤ (t / 2)⁻¹ * ‖f‖ ∧
      T.op (t / 2) h_src = -A ⟨T.op t f, hmem_u⟩ := by
  have ht2 : 0 < t / 2 := half_pos ht
  have happly : ∀ (G₁ G₂ : H →ₗ.[ℝ] H), G₁ = G₂ →
      ∀ {x y : H} (hx : x ∈ G₁.domain) (hy : y ∈ G₂.domain),
        x = y → G₁ ⟨x, hx⟩ = G₂ ⟨y, hy⟩ := by
    intro G₁ G₂ h x y hx hy hxy; cases h; cases hxy; rfl
  have hf₁S : T.op (t / 2) f ∈ S.domain := by
    rw [← S.generator_domain, hgen]; exact hmem₁
  have huS : S.realOperator (t / 2) (T.op (t / 2) f) ∈ S.domain :=
    S.realOperator_mem_domain hf₁S
  have hu_eq : T.op (t / 2) (T.op (t / 2) f) = T.op t f := by
    rw [← T.op_add_apply ht2.le ht2.le, add_halves]
  have hmem_step : T.op (t / 2) (T.op (t / 2) f) ∈ A.domain := by
    rw [hT (t / 2) _, ← hgen, S.generator_domain]; exact huS
  have hmem_u : T.op t f ∈ A.domain := by rwa [← hu_eq]
  have hcomm := S.realOperator_generator_map (s := t / 2) ⟨T.op (t / 2) f, hf₁S⟩
  have hL : S.generator ⟨S.realOperator (t / 2) (T.op (t / 2) f), by
        rw [S.generator_domain]; exact huS⟩ =
      A ⟨T.op t f, hmem_u⟩ :=
    happly S.generator A hgen _ hmem_u ((hT (t / 2) _).symm.trans hu_eq)
  have hR : S.realOperator (t / 2) (S.generator ⟨T.op (t / 2) f, by
        rw [S.generator_domain]; exact hf₁S⟩) =
      T.op (t / 2) (A ⟨T.op (t / 2) f, hmem₁⟩) :=
    (hT (t / 2) _).symm.trans (congrArg (T.op (t / 2)) (happly S.generator A hgen _ hmem₁ rfl))
  have hAu_eq : A ⟨T.op t f, hmem_u⟩ = T.op (t / 2) (A ⟨T.op (t / 2) f, hmem₁⟩) :=
    hL.symm.trans (hcomm.trans hR)
  refine ⟨-(A ⟨T.op (t / 2) f, hmem₁⟩), hmem_u, by rwa [norm_neg], ?_⟩
  exact (map_neg (T.op (t / 2)) _).trans (congrArg Neg.neg hAu_eq.symm)

private lemma dirichletSemigroup_op_generator_variational
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (f : ↥(dirichletL2Submodule d D)) :
    ∃ (h_src : ↥(dirichletL2Submodule d D)) (z_u : ↥(dirichletFormSpace hadm D)),
      ‖h_src‖ ≤ (t / 2)⁻¹ * ‖f‖ ∧
      dirichletFormFst hadm D z_u = (dirichletSemigroup hadm hD).op t f ∧
      ∀ v : ↥(dirichletFormSpace hadm D),
        ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z_u.1).snd⟫ =
          ⟪dirichletFormFst hadm D v, (dirichletSemigroup hadm hD).op (t / 2) h_src⟫ := by
  obtain ⟨hmem₁, hnorm₁⟩ :=
    dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm hD (half_pos ht) f
  obtain ⟨h_src, hmem_u, hnorm, heq⟩ := abstract_op_half_generator_eq
    (dirichletSemigroup hadm hD) (dirichletContractionSemigroup hadm hD)
    (fun _ _ ↦ rfl) (dirichletGenerator hadm hD)
    (dirichletGenerator_eq_generator hadm hD) ht f hmem₁ hnorm₁
  obtain ⟨z_u, hz_fst, hz_var0⟩ :=
    dirichletGenerator_variational hadm hD ⟨(dirichletSemigroup hadm hD).op t f, hmem_u⟩
  exact ⟨h_src, z_u, hnorm, hz_fst, fun v ↦
    (hz_var0 v).trans (congrArg (inner ℝ (dirichletFormFst hadm D v)) heq.symm)⟩

private lemma dirichlet_bounded_rep_mem_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : ↥(dirichletL2Submodule d D)} {z_u : ↥(dirichletFormSpace hadm D)}
    (hz_fst : dirichletFormFst hadm D z_u = u)
    {M_u : ℝ} (hMu_nn : 0 ≤ M_u)
    (hu_ae_bd : ∀ᵐ x ∂volume, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ M_u) :
    ∃ u_fn : EuclideanSpace ℝ (Fin d) → ℝ,
      u_fn =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      (∀ x, x ∉ D → u_fn x = 0) ∧
      (∀ x, |u_fn x| ≤ M_u) ∧
      u_fn ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      ((WithLp.ofLp z_u.1).snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u_fn q.1 - u_fn q.2 := by
  let u_fn : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator fun x ↦
    max (min ((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) M_u) (-M_u)
  have hu_fn_m : Measurable u_fn :=
    (((Lp.stronglyMeasurable u.1).measurable.min measurable_const).max
      measurable_const).indicator hD.measurableSet
  have hu_fn_ae : u_fn =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hu_ae_bd, (mem_dirichletL2Submodule_iff d D).mp u.2]
      with x hbd hD0
    dsimp only [u_fn]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      rcases abs_le.mp hbd with ⟨hl, hu⟩
      rw [min_eq_left hu, max_eq_left hl]
    · rw [Set.indicator_of_notMem hx, hD0 hx]
  have hu_fn_bd : ∀ x, |u_fn x| ≤ M_u := fun x ↦ by
    dsimp only [u_fn]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hMu_nn
  have hz_snd_ae : ((WithLp.ofLp z_u.1).snd :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u_fn q.1 - u_fn q.2 := by
    have hfst : ((WithLp.ofLp z_u.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        u_fn := by
      have h1 : (WithLp.ofLp z_u.1).fst = u.1 := congrArg Subtype.val hz_fst
      rw [h1]; exact hu_fn_ae.symm
    have hJ1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hfst)
    have hJ2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hfst)
    filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm z_u.2, hJ1, hJ2] with q hs h1 h2
    rw [hs, h1, h2]
  have hu_fn_dom : u_fn ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    refine ⟨hu_fn_m, ?_⟩
    have hJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u_fn q.1 - u_fn q.2) ^ 2) (jumpProdMeasure β α ψ κ) := by
      have hmem := (Lp.memLp (WithLp.ofLp z_u.1).snd).ae_eq hz_snd_ae
      exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    let w_J : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2
    have hw_meas : Measurable w_J := measurable_const.mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
    have hw_nn : ∀ q, 0 ≤ w_J q := fun q ↦ mul_nonneg (by norm_num)
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
        q.1 q.2)
    rw [jumpProdMeasure_def, integrable_withDensity_iff_integrable_smul₀'
      (show AEMeasurable (fun q ↦ ENNReal.ofReal
          ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) from hw_meas.aemeasurable.ennreal_ofReal)] at hJ_int
    · rw [Set.univ_prod_univ, integrableOn_univ]
      have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * (w_J q • (u_fn q.1 - u_fn q.2) ^ 2)) (volume.prod volume) := by
        refine (hJ_int.const_mul 2).congr (ae_of_all _ fun q ↦ ?_)
        dsimp only
        rw [show (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 = w_J q from rfl,
          ENNReal.toReal_ofReal (hw_nn q)]
      refine h2.congr (ae_of_all _ fun q ↦ ?_)
      dsimp only [w_J, smul_eq_mul]; ring
    · exact ae_of_all _ fun q ↦ ENNReal.ofReal_lt_top
  exact ⟨u_fn, hu_fn_ae, fun _ hx ↦ Set.indicator_of_notMem hx _, hu_fn_bd, hu_fn_dom,
    hz_snd_ae⟩

private lemma dirichlet_weak_eq_of_reps (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {z_u : ↥(dirichletFormSpace hadm D)}
    {g_rhs : ↥(dirichletL2Submodule d D)}
    (hz_var : ∀ v : ↥(dirichletFormSpace hadm D),
      ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z_u.1).snd⟫ = ⟪dirichletFormFst hadm D v, g_rhs⟫)
    {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_fn_dom : u_fn ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hz_snd_ae : ((WithLp.ofLp z_u.1).snd :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u_fn q.1 - u_fn q.2)
    (hg_fn_ae : g_fn =ᵐ[volume] (g_rhs.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}, 0 < r → Metric.ball x₀ r ⊆ D →
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp w 2 volume →
        w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        (∀ x, x ∉ Metric.ball x₀ r → w x = 0) →
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w u_fn =
          ∫ x, w x * g_fn x := by
  intro x₀ r hr hball w hw_l2 hw_dom hw_zero
  let v : ↥(dirichletFormSpace hadm D) :=
    ⟨toJumpEnergySpace hadm hw_l2 hw_dom,
      mem_dirichletFormSpace_of_ball_support hadm hr hball hw_l2 hw_dom
        (ae_of_all _ hw_zero)⟩
  have hv_snd_ae : ((WithLp.ofLp v.1).snd :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ w q.1 - w q.2 :=
    MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hw_dom).1
  have hL : ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z_u.1).snd⟫ =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w u_fn := by
    rw [L2.inner_def]
    have hrew : ∫ q, ⟪(WithLp.ofLp v.1).snd q, (WithLp.ofLp z_u.1).snd q⟫
          ∂(jumpProdMeasure β α ψ κ) =
        ∫ q, (w q.1 - w q.2) * (u_fn q.1 - u_fn q.2) ∂(jumpProdMeasure β α ψ κ) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_snd_ae, hz_snd_ae] with q h1 h2
      rw [h1, h2, real_inner_eq_re_inner]; simp [mul_comm]
    rw [hrew, jumpProdMeasure_def]
    let w_J : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2
    have hw_meas : Measurable w_J := measurable_const.mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (show AEMeasurable (fun q ↦ ENNReal.ofReal
          ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) from hw_meas.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun q ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ q,
          (ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)).toReal •
            ((w q.1 - w q.2) * (u_fn q.1 - u_fn q.2)) ∂(volume.prod volume) =
        ∫ q, (1 / 2 : ℝ) * ((w q.1 - w q.2) * (u_fn q.1 - u_fn q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have hwnn : 0 ≤ w_J q := mul_nonneg (by norm_num)
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
          q.1 q.2)
      dsimp only
      rw [show (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 = w_J q from rfl,
        ENNReal.toReal_ofReal hwnn, smul_eq_mul]
      dsimp only [w_J]; ring
    rw [hcongr, integral_const_mul,
      nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff hw_dom hu_fn_dom, Set.univ_prod_univ, setIntegral_univ]
  have hR : ⟪dirichletFormFst hadm D v, g_rhs⟫ = ∫ x, w x * g_fn x := by
    rw [show ⟪dirichletFormFst hadm D v, g_rhs⟫ =
        ⟪(dirichletFormFst hadm D v).1, g_rhs.1⟫ from rfl, dirichletL2_inner_eq d]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hw_l2, hg_fn_ae] with x h1 h2
    change ((hw_l2.toLp w : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (g_rhs.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = _
    rw [h1, h2]
  rw [← hL, ← hR]
  exact hz_var v

/-- Existence of bounded representatives `(u_fn, g_fn)` satisfying `IsEllipticWeakSol` for
`u = T_t^D f` ($t > 0$) with explicit $L^2 \to L^\infty$ bounds. -/
theorem exists_dirichletSemigroup_isEllipticWeakSol (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_inf > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      {t : ℝ}, 0 < t → ∀ (f : ↥(dirichletL2Submodule d D)),
      ∃ u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ,
        u_fn =ᵐ[volume] (((dirichletSemigroup hadm hD).op t f).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) ∧
        (∀ x, x ∉ D → u_fn x = 0) ∧
        (∀ x, x ∉ D → g_fn x = 0) ∧
        IsEllipticWeakSol hadm D u_fn g_fn
          (C_inf * jumpUltraL1L2 β α d t * ‖f‖)
          (C_inf * jumpUltraL1L2 β α d (t / 2) * (t / 2)⁻¹ * ‖f‖) := by
  obtain ⟨C_inf, hC_inf, hl2i⟩ := dirichletSemigroup_l2_to_linfty_ae hadm
  refine ⟨C_inf, hC_inf, fun {D} hD {t} ht f ↦ ?_⟩
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨h_src, z_u, hsrc_norm, hz_fst, hz_var⟩ :=
    dirichletSemigroup_op_generator_variational hadm hD ht f
  let u := (dirichletSemigroup hadm hD).op t f
  let g_rhs := (dirichletSemigroup hadm hD).op (t / 2) h_src
  let M_u : ℝ := C_inf * jumpUltraL1L2 β α d t * ‖f‖
  let M_g : ℝ := C_inf * jumpUltraL1L2 β α d (t / 2) * (t / 2)⁻¹ * ‖f‖
  have hMu_nn : 0 ≤ M_u :=
    mul_nonneg (mul_nonneg hC_inf.le (jumpUltraL1L2_nonneg β α d ht.le)) (norm_nonneg f)
  have hMg_nn : 0 ≤ M_g :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_inf.le (jumpUltraL1L2_nonneg β α d ht2.le))
      (inv_nonneg.mpr ht2.le)) (norm_nonneg f)
  have hu_ae_bd : ∀ᵐ x ∂volume, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ M_u :=
    hl2i hD ht f
  have hg_ae_bd : ∀ᵐ x ∂volume,
      |(g_rhs.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ M_g := by
    filter_upwards [hl2i hD ht2 h_src] with x hx
    refine hx.trans ?_
    calc C_inf * jumpUltraL1L2 β α d (t / 2) * ‖h_src‖
        ≤ C_inf * jumpUltraL1L2 β α d (t / 2) * ((t / 2)⁻¹ * ‖f‖) :=
          mul_le_mul_of_nonneg_left hsrc_norm
            (mul_nonneg hC_inf.le (jumpUltraL1L2_nonneg β α d ht2.le))
      _ = M_g := by dsimp only [M_g]; ring
  obtain ⟨u_fn, hu_fn_ae, hu_fn_zero, hu_fn_bd, hu_fn_dom, hz_snd_ae⟩ :=
    dirichlet_bounded_rep_mem_domain hadm hD hz_fst hMu_nn hu_ae_bd
  let g_fn : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator fun x ↦
    max (min ((g_rhs.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) M_g) (-M_g)
  have hg_fn_m : Measurable g_fn :=
    (((Lp.stronglyMeasurable g_rhs.1).measurable.min measurable_const).max
      measurable_const).indicator hD.measurableSet
  have hg_fn_ae : g_fn =ᵐ[volume] (g_rhs.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hg_ae_bd, (mem_dirichletL2Submodule_iff d D).mp g_rhs.2] with x hbd hD0
    dsimp only [g_fn]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      rcases abs_le.mp hbd with ⟨hl, hu⟩
      rw [min_eq_left hu, max_eq_left hl]
    · rw [Set.indicator_of_notMem hx, hD0 hx]
  have hg_fn_bd : ∀ x, |g_fn x| ≤ M_g := fun x ↦ by
    dsimp only [g_fn]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hMg_nn
  refine ⟨u_fn, g_fn, hu_fn_ae, hu_fn_zero, fun _ hx ↦ Set.indicator_of_notMem hx _,
    ⟨hu_fn_dom, hg_fn_m, hMu_nn, hMg_nn, hu_fn_bd, hg_fn_bd,
      dirichlet_weak_eq_of_reps hadm hz_var hu_fn_dom hz_snd_ae hg_fn_ae⟩⟩

lemma radialCutoff_sq_props_ell {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r r' : ℝ}
    (hr : r < r') :
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    LipschitzWith ⟨(r' - r)⁻¹, inv_nonneg.mpr (sub_pos.mpr hr).le⟩ η ∧
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → η x = 0) ∧
    LipschitzWith
        ⟨2 * (r' - r)⁻¹, mul_nonneg zero_le_two (inv_nonneg.mpr (sub_pos.mpr hr).le)⟩
        (fun x ↦ η x ^ 2) ∧
    (∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → η x ^ 2 = 0) := by
  intro η
  have hbd := radialCutoff_bounds x₀ r r'
  have hzero : ∀ x, x ∉ Metric.ball x₀ r' → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hr hx
  exact ⟨lipschitzWith_radialCutoff x₀ hr, hbd, hzero, lipschitzWith_radialCutoff_sq x₀ hr,
    fun x ↦ ⟨sq_nonneg _, by nlinarith [(hbd x).1, (hbd x).2]⟩,
    fun x hx ↦ by rw [hzero x hx, zero_pow two_ne_zero]⟩

lemma integrable_dirichlet_bilinear_prod (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hm := (hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)
  have hn := (hv.1.comp measurable_fst).sub (hv.1.comp measurable_snd)
  have hi1 := integrableOn_univ.mp (Set.univ_prod_univ ▸ hu.2)
  have hi2 := integrableOn_univ.mp (Set.univ_prod_univ ▸ hv.2)
  refine ((hi1.add hi2).const_mul (1 / 2 : ℝ)).mono'
    ((hm.mul hn).mul hJ_meas).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hJ := hJ_nn q.1 q.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hJ]
  dsimp only [Pi.add_apply]
  nlinarith [sq_abs (u q.1 - u q.2), sq_abs (v q.1 - v q.2),
    sq_nonneg (|u q.1 - u q.2| - |v q.1 - v q.2|)]

end EllipticWeakEquation

end ProbabilityTheory
