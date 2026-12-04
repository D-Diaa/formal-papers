module

public import PaperLib.AlgebraicGeometry.TangentPositivity.ContractionSurface
public import PaperLib.AlgebraicGeometry.TangentPositivity.SplittingMultiset
public import PaperLib.AlgebraicGeometry.TangentPositivity.ZariskiCone

/-!
# Uniform Family Splitting, Quadric-Cone Exclusion, and Exterior-Rank Surface Rigidity

This module combines the Birkhoff–Grothendieck exterior-power splitting calculus
(`SplittingMultiset`), smooth projective Zariski cone linearity and the quadratic cone witness
(`ZariskiCone`), and projection-formula surface intersection forms (`ContractionSurface`) to
establish:

1. **Uniform rational-curve splitting dichotomy and boundary unsplitness**: constant-degree ample
   rank-$r$ splitting families whose $p$-th exterior power splitting-injects at one point into
   $\bigwedge^p \tau_{n, d}$ are either uniformly $\mathrm{rep}_r(1)$ ($\delta = r$) or uniformly
   $\tau^{+}_{r - 1}$ ($\delta = r + 1$, $r - 1 \le d$, $\mu_{i_0} \preceq_{\mathrm{inj}}
   \tau^{+}_d$), with irreducible boundary degenerations ($\lvert L \rvert < 2$) when $2 \le r$ or
   $\deg = r$, and sharpness at $r = 1$.
2. **Nonlinear quadric-cone VMRT exclusion and threefold splitting obstructions**: on the smooth
   quadratic VMRT cone in $\mathbb{Q}^3$, only $W = \bot$ lies in all smooth tangent spaces,
   matching the $\tau_{3, 1}$ splitting obstructions and $p = 3$ top exterior coincidence.
3. **General exterior-rank binomial bound and surface rigidity**: for $1 \le p \le r$,
   $\binom{r}{p} \le \binom{n}{p}$ holds if and only if $r \le n$; for $1 \le n \le p \le r$,
   $\binom{r}{p} \le \binom{n}{p}$ forces $p = r = n$ and rank-$1$ determinant $\bigwedge^p \mu$ of
   degree $\ge n$, yielding `IsQuadricSurfaceForm B K` on ruled surfaces at $n = 2$.

## Main declarations

- `PaperLib.AlgebraicGeometry.uniform_splitting_dichotomy_of_extPow_injectsInto`,
  `PaperLib.AlgebraicGeometry.length_lt_two_of_uniform_splitting_degeneration`,
  `PaperLib.AlgebraicGeometry.exists_rank_one_splitting_degeneration_length_two`.
- `PaperLib.AlgebraicGeometry.eq_bot_of_le_zariskiConeTangent_quadricConeSet`,
  `PaperLib.AlgebraicGeometry.not_splittingInjectsInto_minimalTangentPosPart_two_quadric_three`,
  `PaperLib.AlgebraicGeometry.not_splittingInjectsInto_replicate_three_quadric_three`,
  `PaperLib.AlgebraicGeometry.not_splittingInjectsInto_extPow_two_replicate_three_quadric_three`,
  `PaperLib.AlgebraicGeometry.splittingExtPow_three_replicate_eq_quadric_three`.
- `PaperLib.AlgebraicGeometry.choose_lt_choose_of_lt`,
  `PaperLib.AlgebraicGeometry.choose_le_choose_iff_of_le`,
  `PaperLib.AlgebraicGeometry.eq_and_splittingExtPow_of_choose_le`,
  `PaperLib.AlgebraicGeometry.ruled_isQuadricSurfaceForm_of_splittingExtPow`.
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Uniform Rational-Curve Splitting Dichotomy and Rank-$\ge 2$ Boundary Unsplitness -/

section UniformSplittingDichotomy

/-- **Uniform rational-curve family splitting dichotomy.** Let $(\mu_i)_{i \in I}$ be a family of
ample rank-$r$ splitting multisets of constant degree $\delta$. If there exist $i_0 \in I$,
$1 \le p \le r$, and $n, d \in \mathbb{N}$ such that
$\bigwedge^p \mu_{i_0} \preceq_{\mathrm{inj}} \bigwedge^p \tau_{n, d}$, then either $\delta = r$
and $\mu_i = \mathrm{rep}_r(1)$ for all $i$, or $1 \le r$, $\delta = r + 1$, $r - 1 \le d$,
$\mu_{i_0} \preceq_{\mathrm{inj}} \tau^{+}_d$, and $\mu_i = \tau^{+}_{r - 1}$ for all $i$. -/
theorem uniform_splitting_dichotomy_of_extPow_injectsInto
    {I : Type*} {μ : I → Multiset ℤ} {r : ℕ} {δ : ℤ}
    (hamp : ∀ i : I, IsAmpleSplitting (μ i)) (hcard : ∀ i : I, (μ i).card = r)
    (hsum : ∀ i : I, (μ i).sum = δ) (i₀ : I) {p n d : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hinj : SplittingInjectsInto (splittingExtPow p (μ i₀))
      (splittingExtPow p (minimalTangentSplitting n d))) :
    (δ = (r : ℤ) ∧ ∀ i : I, μ i = Multiset.replicate r 1) ∨
      (1 ≤ r ∧ δ = (r : ℤ) + 1 ∧ r - 1 ≤ d ∧
        SplittingInjectsInto (μ i₀) (minimalTangentPosPart d) ∧
        ∀ i : I, μ i = minimalTangentPosPart (r - 1)) := by
  have hr : 1 ≤ r := hp.trans hpr
  obtain ⟨-, hcases⟩ :=
    (hamp i₀).eq_replicate_or_eq_minimalTangentPosPart_of_splittingExtPow_injectsInto hp
      ((hcard i₀).symm ▸ hpr) hinj
  rcases hcases with hrep₀ | hpos₀
  · left
    have hδ : δ = (r : ℤ) := by
      have hs := hsum i₀; rw [hrep₀, hcard i₀, Multiset.sum_replicate] at hs; simpa using hs.symm
    refine ⟨hδ, fun i ↦ ?_⟩
    have hi : (μ i).sum = ((μ i).card : ℤ) := by rw [hsum i, hcard i, hδ]
    simpa [hcard i] using (hamp i).sum_eq_card_iff.mp hi
  · right
    rw [hcard i₀] at hpos₀
    have hδ : δ = (r : ℤ) + 1 := by
      have hs := hsum i₀; rw [hpos₀, sum_minimalTangentPosPart] at hs; omega
    obtain ⟨hrd, hinj_pos⟩ :=
      le_and_splittingInjectsInto_minimalTangentPosPart_of_extPow hr hp hpr (hpos₀ ▸ hinj)
    refine ⟨hr, hδ, hrd, hpos₀.symm ▸ hinj_pos, fun i ↦ ?_⟩
    have hi : (μ i).sum = ((μ i).card : ℤ) + 1 := by rw [hsum i, hcard i, hδ]
    simpa [hcard i] using ((hamp i).sum_eq_card_add_one_iff.mp hi).2

/-- **Rank-$\ge 2$ and balanced boundary degeneration unsplitness.** If $\mu$ is an ample rank-$r$
splitting multiset ($1 \le p \le r$) satisfying
$\bigwedge^p \mu \preceq_{\mathrm{inj}} \bigwedge^p \tau_{n, d}$ and either $2 \le r$ or
$\deg(\mu) = r$, then any degeneration list $L$ of ample rank-$r$ splitting multisets with
$\sum_{\nu \in L} \deg(\nu) \le \deg(\mu)$ has length $\lvert L \rvert < 2$. -/
theorem length_lt_two_of_uniform_splitting_degeneration
    {μ : Multiset ℤ} {r p n d : ℕ} (hμ : IsAmpleSplitting μ) (hcard : μ.card = r)
    (hp : 1 ≤ p) (hpr : p ≤ r)
    (hinj : SplittingInjectsInto (splittingExtPow p μ)
      (splittingExtPow p (minimalTangentSplitting n d)))
    (hstrong : 2 ≤ r ∨ μ.sum = (r : ℤ)) {L : List (Multiset ℤ)}
    (hL : ∀ ν ∈ L, IsAmpleSplitting ν ∧ ν.card = r)
    (hdeg : (L.map Multiset.sum).sum ≤ μ.sum) :
    L.length < 2 := by
  obtain ⟨hsum_le, -⟩ :=
    hμ.eq_replicate_or_eq_minimalTangentPosPart_of_splittingExtPow_injectsInto
      hp (hcard.symm ▸ hpr) hinj
  rw [hcard] at hsum_le
  exact length_lt_two_of_isAmpleSplitting_list (hp.trans hpr)
    (fun ν hν ↦ (hL ν hν).1) (fun ν hν ↦ (hL ν hν).2) (hdeg.trans hsum_le)
    (hstrong.imp id fun hsum_eq ↦ hdeg.trans_eq hsum_eq)

/-- Sharpness of `2 ≤ r ∨ μ.sum = (r : ℤ)` in `length_lt_two_of_uniform_splitting_degeneration`:
at rank $r = 1$, $\mu = \tau^{+}_0 = \{2\}$ splitting-injects into $\tau_{2, 1}$ yet degenerates
into the reducible list $[\{1\}, \{1\}]$ of length $2$. -/
theorem exists_rank_one_splitting_degeneration_length_two :
    IsAmpleSplitting (minimalTangentPosPart 0) ∧
    (minimalTangentPosPart 0).card = 1 ∧
    SplittingInjectsInto (splittingExtPow 1 (minimalTangentPosPart 0))
      (splittingExtPow 1 (minimalTangentSplitting 2 1)) ∧
    ∃ L : List (Multiset ℤ),
      (∀ ν ∈ L, IsAmpleSplitting ν ∧ ν.card = 1) ∧
      (L.map Multiset.sum).sum = (minimalTangentPosPart 0).sum ∧
      L.length = 2 := by
  refine ⟨isAmpleSplitting_minimalTangentPosPart 0, card_minimalTangentPosPart 0, ?_,
    [({1} : Multiset ℤ), {1}], fun ν hν ↦ ?_, by simp, rfl⟩
  · rw [splittingExtPow_one, splittingExtPow_one,
      minimalTangentSplitting_eq_minimalTangentPosPart (by decide)]
    exact minimalTangentPosPart_splittingInjectsInto_mono (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hν
    rcases hν with rfl | rfl <;> exact ⟨by simp, by simp⟩

end UniformSplittingDichotomy

/-! ### 2. Nonlinear Quadric-Cone Exclusion and Threefold Splitting Obstructions -/

section QuadricConeExclusion

/-- **Nonlinear quadric-cone VMRT exclusion.** On `(quadricConeSet, quadricConeSmoothLocus)` in
$\mathbb{Q}^3$, a submodule $W \le \mathbb{Q}^3$ lies in `zariskiConeTangent quadricConeSet z` for
every `z ∈ quadricConeSmoothLocus` if and only if $W = \bot$. -/
theorem eq_bot_of_le_zariskiConeTangent_quadricConeSet
    (W : Submodule ℚ (Fin 3 → ℚ)) :
    (∀ z ∈ quadricConeSmoothLocus ℚ, W ≤ zariskiConeTangent (quadricConeSet ℚ) z) ↔ W = ⊥ := by
  refine ⟨fun hW ↦ le_bot_iff.mp ?_, fun hW z _ ↦ hW ▸ bot_le⟩
  rw [← zariskiConeVertex_quadricConeSet (K := ℚ)]
  exact le_zariskiConeVertex hW

private theorem splittingCountGe_one_quadric_three :
    splittingCountGe 1 (minimalTangentSplitting 3 1) = 2 := by
  rw [minimalTangentSplitting_def, ← minimalTangentPosPart_def, splittingCountGe_add,
    splittingCountGe_one_minimalTangentPosPart, splittingCountGe_replicate]
  decide

/-- Splitting-multiset obstruction on the $3$-dimensional quadric $\mathcal{Q}_3$:
$\tau^{+}_2 = \{2, 1, 1\}$ does not splitting-inject into $\tau_{3, 1} = \{2, 1, 0\}$. -/
theorem not_splittingInjectsInto_minimalTangentPosPart_two_quadric_three :
    ¬ SplittingInjectsInto (minimalTangentPosPart 2) (minimalTangentSplitting 3 1) := by
  intro hinj
  have h1 := (splittingInjectsInto_iff.mp hinj).2 1
  rw [splittingCountGe_one_minimalTangentPosPart, splittingCountGe_one_quadric_three] at h1
  omega

/-- Splitting-multiset obstruction on $\mathcal{Q}_3$: the balanced rank-$3$ ample splitting
$\mathrm{rep}_3(1)$ does not splitting-inject into $\tau_{3, 1}$. -/
theorem not_splittingInjectsInto_replicate_three_quadric_three :
    ¬ SplittingInjectsInto (Multiset.replicate 3 1) (minimalTangentSplitting 3 1) := by
  intro hinj
  have h1 := (splittingInjectsInto_iff.mp hinj).2 1
  rw [splittingCountGe_replicate, splittingCountGe_one_quadric_three] at h1
  exact absurd h1 (by decide)

/-- Exterior-square splitting obstruction on $\mathcal{Q}_3$:
$\bigwedge^2 \mathrm{rep}_3(1) = \{2, 2, 2\}$ does not splitting-inject into
$\bigwedge^2 \tau_{3, 1} = \{3, 2, 1\}$. -/
theorem not_splittingInjectsInto_extPow_two_replicate_three_quadric_three :
    ¬ SplittingInjectsInto (splittingExtPow 2 (Multiset.replicate 3 1))
      (splittingExtPow 2 (minimalTangentSplitting 3 1)) := by
  intro hinj
  have h2 := (splittingInjectsInto_iff.mp hinj).2 2
  have htau : minimalTangentSplitting 3 1 = 2 ::ₘ 1 ::ₘ 0 ::ₘ 0 := by
    rw [minimalTangentSplitting_def]; rfl
  rw [splittingExtPow_replicate, splittingCountGe_replicate, htau, splittingExtPow_cons,
    splittingExtPow_cons, splittingExtPow_one, splittingExtPow_one,
    splittingExtPow_of_card_lt (by simp : (0 ::ₘ (0 : Multiset ℤ)).card < 2), zero_add] at h2
  simp only [splittingCountGe_add, splittingCountGe_splittingTwist, splittingCountGe_cons,
    splittingCountGe_zero] at h2
  exact absurd h2 (by decide)

/-- Top exterior coincidence on $\mathcal{Q}_3$: at $p = 3$, both $\bigwedge^3 \mathrm{rep}_3(1)$
and $\bigwedge^3 \tau_{3, 1}$ equal $\{3\}$, contrasting with the $p \in \{1, 2\}$ obstructions. -/
theorem splittingExtPow_three_replicate_eq_quadric_three :
    splittingExtPow 3 (Multiset.replicate 3 1) = {3} ∧
    splittingExtPow 3 (minimalTangentSplitting 3 1) = {3} ∧
    splittingExtPow 3 (Multiset.replicate 3 1) =
      splittingExtPow 3 (minimalTangentSplitting 3 1) := by
  have hrep : splittingExtPow 3 (Multiset.replicate 3 1) = {3} := by
    rw [splittingExtPow_replicate]; rfl
  have htau : splittingExtPow 3 (minimalTangentSplitting 3 1) = {3} := by
    have htop := splittingExtPow_card (minimalTangentSplitting 3 1)
    rw [card_minimalTangentSplitting (by decide), sum_minimalTangentSplitting] at htop
    exact htop
  exact ⟨hrep, htau, hrep.trans htau.symm⟩

end QuadricConeExclusion

/-! ### 3. Exterior-Rank Binomial Monotonicity and Ruled-Surface Rigidity -/

section ExteriorRankAndSurfaceRigidity

/-- Strict monotonicity of binomial coefficients in the top argument: for $1 \le p \le r$ and
$n < r$, one has $\binom{n}{p} < \binom{r}{p}$. -/
theorem choose_lt_choose_of_lt {p n r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) (hnr : n < r) :
    n.choose p < r.choose p := by
  by_cases hnp : n < p
  · rw [Nat.choose_eq_zero_of_lt hnp]
    exact Nat.choose_pos hpr
  · have hpn : p ≤ n := Nat.le_of_not_lt hnp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    have hstep : n.choose (q + 1) < (n + 1).choose (q + 1) := by
      rw [Nat.choose_succ_succ n q]
      exact lt_add_of_pos_left _ (Nat.choose_pos (by omega))
    exact hstep.trans_le (Nat.choose_le_choose (q + 1) hnr)

/-- Binomial rank bound: when $1 \le p \le r$, $\binom{r}{p} \le \binom{n}{p}$ holds if and only
if $r \le n$. -/
theorem choose_le_choose_iff_of_le {p n r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    r.choose p ≤ n.choose p ↔ r ≤ n := by
  refine ⟨fun h ↦ ?_, Nat.choose_le_choose p⟩
  by_contra hnr
  exact (choose_lt_choose_of_lt hp hpr (Nat.lt_of_not_le hnr)).not_ge h

/-- **Exterior-power determinant collapse.** Whenever $1 \le n \le p \le r$ and
$\binom{r}{p} \le \binom{n}{p}$, one has $p = n$ and $r = n$, and for every ample rank-$r$
splitting multiset $\mu$, $\bigwedge^p \mu$ is an ample rank-$1$ splitting of degree
$\deg(\bigwedge^p \mu) = \deg(\mu) \ge n$. -/
theorem eq_and_splittingExtPow_of_choose_le
    {n p r : ℕ} (hn : 1 ≤ n) (hnp : n ≤ p) (hpr : p ≤ r) (hchoose : r.choose p ≤ n.choose p) :
    p = n ∧ r = n ∧
      ∀ μ : Multiset ℤ, IsAmpleSplitting μ → μ.card = r →
        IsAmpleSplitting (splittingExtPow p μ) ∧ (splittingExtPow p μ).card = 1 ∧
          (splittingExtPow p μ).sum = μ.sum ∧ (n : ℤ) ≤ (splittingExtPow p μ).sum := by
  have hrn : r ≤ n := (choose_le_choose_iff_of_le (hn.trans hnp) hpr).mp hchoose
  have hp_eq : p = n := by omega
  have hr_eq : r = n := by omega
  subst hp_eq hr_eq
  refine ⟨rfl, rfl, fun μ hμ hcard ↦ ⟨hμ.splittingExtPow hn,
    by rw [card_splittingExtPow, hcard, Nat.choose_self],
    by rw [← hcard, splittingExtPow_card, Multiset.sum_singleton], ?_⟩⟩
  rw [← hcard, splittingExtPow_card, Multiset.sum_singleton]
  simpa [hcard] using hμ.card_le_sum

/-- **Ruled-surface Kovács rigidity for $p \ge 2$.** Suppose $(D, B, K)$ has a ruled-surface
intersection form of invariants $e \ge 0$ and $g \in \mathbb{N}$ via $\psi : D \simeq^+ \mathbb{Z}
\times \mathbb{Z}$, with $-K = A + E_{\mathrm{eff}}$ satisfying $B(A, c_0) > 0$,
$B(E_{\mathrm{eff}}, f_0) \ge 0$, and $B(E_{\mathrm{eff}}, c_+) \ge 0$. If there exist $2 \le p
\le r$ with $\binom{r}{p} \le \binom{2}{p}$ and ample rank-$r$ splitting multisets $\mu_F$ (and
$\mu_C$ when $g = 0$) whose $p$-th exterior degrees bound $B(A, f_0)$ (and $B(A, c_0)$ when
$g = 0$) from below, then $(D, B, K)$ has quadric-surface intersection form
(`IsQuadricSurfaceForm B K`). -/
theorem ruled_isQuadricSurfaceForm_of_splittingExtPow
    {D : Type*} [AddCommGroup D] {B : LinearMap.BilinForm ℤ D} {K : D}
    {e : ℤ} {g : ℕ} (he : 0 ≤ e) (ψ : D ≃+ ℤ × ℤ)
    (hB : ∀ x y : D, B x y = ProjectiveBundle.ruledIntersectBilinForm e (ψ x) (ψ y))
    (hK : ψ K = ProjectiveBundle.ruledCanonicalClass e (g : ℤ))
    {A E_eff : D} (hanti : -K = A + E_eff)
    (hAC_pos : 0 < B A (ψ.symm ProjectiveBundle.ruledSectionClass))
    {p r : ℕ} (hp : 2 ≤ p) (hpr : p ≤ r) (hchoose : r.choose p ≤ (2 : ℕ).choose p)
    {μ_F : Multiset ℤ} (hμF : IsAmpleSplitting μ_F) (hμF_card : μ_F.card = r)
    (hAF : (splittingExtPow p μ_F).sum ≤ B A (ψ.symm ProjectiveBundle.ruledFibreClass))
    (hC : g = 0 → ∃ μ_C : Multiset ℤ, IsAmpleSplitting μ_C ∧ μ_C.card = r ∧
      (splittingExtPow p μ_C).sum ≤ B A (ψ.symm ProjectiveBundle.ruledSectionClass))
    (hEF : 0 ≤ B E_eff (ψ.symm ProjectiveBundle.ruledFibreClass))
    (hEC : 0 ≤ B E_eff (ψ.symm (ProjectiveBundle.ruledPosSectionClass e))) :
    IsQuadricSurfaceForm B K := by
  obtain ⟨-, -, hmult⟩ := eq_and_splittingExtPow_of_choose_le (n := 2) (by decide) hp hpr hchoose
  have hAF2 : (2 : ℤ) ≤ B A (ψ.symm ProjectiveBundle.ruledFibreClass) :=
    (hmult μ_F hμF hμF_card).2.2.2.trans hAF
  have hAC2 : g = 0 → (2 : ℤ) ≤ B A (ψ.symm ProjectiveBundle.ruledSectionClass) := fun hg0 ↦ by
    obtain ⟨μ_C, hμC, hμC_card, hμC_le⟩ := hC hg0
    exact (hmult μ_C hμC hμC_card).2.2.2.trans hμC_le
  have hdich := anticanonical_deg_two_surface_dichotomy_intrinsic (B := B) (K := K)
    (Or.inr ⟨e, g, ψ, A, E_eff, he, hB, hK, hanti, hAC_pos, hAF2, hAC2, hEF, hEC⟩)
  rcases hdich with hP2 | hQ2
  · obtain ⟨φ, hφB, -⟩ := hP2
    let f₀ : D := ψ.symm ProjectiveBundle.ruledFibreClass
    have hff : B f₀ f₀ = 0 := by
      rw [hB f₀ f₀, ψ.apply_symm_apply]; simp
    have hKf : B K f₀ = -2 := by
      rw [hB K f₀, hK, ψ.apply_symm_apply]; simp
    have hφf : φ f₀ = 0 := by
      have hmul : φ f₀ * φ f₀ = 0 := by simpa [hφB f₀ f₀] using hff
      exact mul_self_eq_zero.mp hmul
    rw [hφB K f₀, hφf, mul_zero] at hKf
    omega
  · exact hQ2

end ExteriorRankAndSurfaceRigidity

end PaperLib.AlgebraicGeometry

end
