module

public import PaperLib.Dynamics.Billiard.LazutkinCoordinates
public import PaperLib.Meta.Megatheorem
import PaperLib.Dynamics.Billiard.LazutkinTwistExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moser's Differentiable Twist Theorem and Lazutkin Whispering-Gallery Caustics

This module establishes the KAM persistence of invariant rotational curves for exact
area-preserving monotone twist maps of the cylinder and proves Lazutkin's theorem on
positive-measure Cantor families of whispering-gallery caustics near the boundary of a strictly
convex smooth planar billiard from a single uniform KAM twist pillar:

- **Unmarked base cases and sharpness results under standard Lean axioms**:
  - `Dynamics.moser_twist_integrable_base_case`: explicit horizontal invariant rotational circles
    for integrable `C¹` monotone twist maps `(x, y) ↦ (x + α y, y)`.
  - `Dynamics.not_moser_twist_without_exactness` and
    `Dynamics.exists_arbitrarily_close_nonexact_twist_without_invariantCurve`: non-existence of
    invariant rotational curves for arbitrarily small non-exact vertical shifts
    `(x, y) ↦ (x + α y, y + δ)` (`δ ≠ 0`), proving sharpness of the exactness hypothesis.
  - `Dynamics.lazutkin_billiard_unitCircle_explicit`: explicit positive-measure Cantor family of
    Diophantine whispering-gallery caustics `(u ≡ π ω, ψ = id)` near the boundary of the unit
    circle `unitCircleBilliard`.
- **Single canonical published KAM pillar (`megatheorem`)**:
  - `PaperLib.Dynamics.Billiard.moser_differentiable_twist_theorem_uniform`: Moser's uniform
    differentiable twist theorem (Moser 1962, Theorem 1; Rüssmann 1970, Hauptsatz; Rüssmann 1983,
    LNM 1007; Moser 2001, §II.4), where the `C^{333}` perturbation threshold `ε₀ > 0` is uniform
    across all `(γ, τ)`-Diophantine rotation numbers (`1 < τ ≤ 3/2`) in the interior frequency
    band `2π ω ∈ (α(a + (b - a)/4), α(b - (b - a)/4))`.
- **Derived `@[megatheorem_corollary]` consequences (including Moser's fixed-`ω` twist theorem
  and Lazutkin's whispering-gallery caustic theorem)**:
  - `Dynamics.moser_differentiable_twist_theorem`: fixed-`ω` specialization of
    `PaperLib.Dynamics.Billiard.moser_differentiable_twist_theorem_uniform`.
  - `Dynamics.lazutkin_billiard_whispering_gallery_caustics`: Lazutkin's theorem (Lazutkin 1973,
    Theorem 1), proved from `moser_differentiable_twist_theorem_uniform` via the global exact
    twist-map reduction `PaperLib.Dynamics.Billiard.exists_global_twist_reduction_of_billiard`.
  - `Dynamics.exists_isInvariantRotationalCurve_of_moser_perturbation`,
    `Dynamics.volume_invariantRotationalCurveUnion_pos_of_moser_perturbation`,
    `Dynamics.nonempty_invariantRotationalCurveUnion_of_moser_perturbation`,
    `Dynamics.exists_diophantine_billiardWhisperingCurve_of_strictlyConvex`, and
    `Dynamics.exists_billiardWhisperingCurve_near_boundary`.

## References

- J. Moser, *On invariant curves of area-preserving mappings of an annulus*, *Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II* (1962), 1–20, Theorem 1 (MR 0147741, Zbl 0107.29301).
- H. Rüssmann, *Kleine Nenner I: Über invariante Kurven differenzierbarer Abbildungen eines
  Kreisringes*, *Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II* (1970), 67–105, Hauptsatz
  (MR 0274880, Zbl 0219.58006).
- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*, *Izv.
  Akad. Nauk SSSR Ser. Mat.* 37 (1973), 186–216; English transl. *Math. USSR-Izv.* 7 (1973),
  185–214, Theorem 1 (doi:10.1070/im1973v007n01abeh001932).
- H. Rüssmann, *On the existence of invariant curves of twist mappings of an annulus*, *Lecture
  Notes in Mathematics* 1007 (1983), 677–718 (doi:10.1007/BFb0061441).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995 (ISBN 978-0-521-57557-7, doi:10.1017/CBO9780511809187).
- J. Moser, *Stable and Random Motions in Dynamical Systems*, Princeton Landmarks in Mathematics,
  Princeton University Press, 2001, §II.4 (ISBN 978-0-691-08910-2, doi:10.1515/9781400882694).
- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American
  Mathematical Society, 2005 (ISBN 978-0-8218-3919-5, doi:10.1090/stml/030).
-/

public section

namespace PaperLib.Dynamics.Billiard

open MeasureTheory Set
open scoped ENNReal

/-- **Uniform Moser differentiable twist theorem** (J. Moser, *On invariant curves of
area-preserving mappings of an annulus*, *Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II*
(1962), 1–20, Theorem 1, MR 0147741, Zbl 0107.29301; H. Rüssmann, *Kleine Nenner I: Über
invariante Kurven differenzierbarer Abbildungen eines Kreisringes*, *Nachr. Akad. Wiss.
Göttingen Math.-Phys. Kl. II* (1970), 67–105, Hauptsatz, MR 0274880, Zbl 0219.58006; H. Rüssmann,
*On the existence of invariant curves of twist mappings of an annulus*, *Lecture Notes in
Mathematics* 1007 (1983), 677–718, doi:10.1007/BFb0061441; J. Moser, *Stable and Random Motions
in Dynamical Systems*, Princeton Landmarks in Mathematics, Princeton University Press, 2001,
§II.4, ISBN 978-0-691-08910-2, doi:10.1515/9781400882694): for every $C^{333}$ integrable monotone
twist profile
$\alpha : \mathbb{R} \to \mathbb{R}$ with $\alpha'(y) \ge \beta_0 > 0$, every strip $a < b$, and
every Diophantine parameter pair $(\gamma, \tau)$ with $\gamma > 0$ and $1 < \tau \le 3/2$, there
exists a uniform threshold $\varepsilon_0 > 0$ such that every $C^{333}$ exact monotone twist map
$(F, S)$ with twist constant $\beta_0$ within $\varepsilon_0$ of
$(x, y) \mapsto (x + \alpha(y), y)$ in $C^{333}$ on $\mathbb{R} \times [a, b]$ admits a $C^1$
invariant rotational curve in $\mathbb{R} \times (a, b)$ for every $(\gamma, \tau)$-Diophantine
rotation number $\omega$ satisfying
$2\pi\omega \in (\alpha(a + (b - a)/4), \alpha(b - (b - a)/4))$, and moreover the union of
$(\gamma_{\mathrm{dio}}, \tau)$-Diophantine invariant rotational curves of $F$ in
$[0, 2\pi] \times [a, b]$ has strictly positive two-dimensional Lebesgue measure for some
$\gamma_{\mathrm{dio}} > 0$.
-/
megatheorem moser_differentiable_twist_theorem_uniform
    {α : ℝ → ℝ} {β₀ a b γ τ : ℝ}
    (hβ₀ : 0 < β₀)
    (hα_cd : ContDiff ℝ 333 α)
    (hα_twist : ∀ y : ℝ, β₀ ≤ deriv α y)
    (hab : a < b)
    (hγ : 0 < γ)
    (hτ : 1 < τ)
    (hτ_le : τ ≤ 3 / 2) :
    ∃ ε₀ > (0 : ℝ),
      ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ),
        _root_.Dynamics.IsExactMonotoneTwistMap F S β₀ →
        ContDiff ℝ 333 F →
        (∀ k ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a b,
          ‖iteratedFDeriv ℝ k F z -
            iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ < ε₀) →
        (∀ ω : ℝ, _root_.Dynamics.IsDiophantineRotNum ω γ τ →
          2 * Real.pi * ω ∈ Set.Ioo (α (a + (b - a) / 4)) (α (b - (b - a) / 4)) →
          ∃ u ψ : ℝ → ℝ, _root_.Dynamics.IsInvariantRotationalCurve F a b ω u ψ) ∧
        ∃ γ_dio > (0 : ℝ),
          0 < volume ((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
            _root_.Dynamics.diophantineRotationalCurveUnion F a b γ_dio τ)

end PaperLib.Dynamics.Billiard

namespace Dynamics

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

/-! ### Unmarked base cases and exactness sharpness under standard Lean axioms -/

section BaseCasesAndSharpness

/-- **Integrable base case of Moser's twist theorem.** For any `C¹` monotone twist profile
`α : ℝ → ℝ` with `0 < β₀ ≤ deriv α y`, any strip `a < b`, and any rotation number `ω` with
`2π ω ∈ (α a, α b)`, the integrable twist map `(x, y) ↦ (x + α y, y)` admits a unique level
`y₀ ∈ (a, b)` forming a horizontal invariant rotational circle `u ≡ y₀` with identity lift
`ψ = id`. -/
theorem moser_twist_integrable_base_case {α : ℝ → ℝ} {β₀ a b ω : ℝ}
    (hβ₀ : 0 < β₀) (hα_diff : Differentiable ℝ α) (hα_twist : ∀ y : ℝ, β₀ ≤ deriv α y)
    (hab : a < b) (hω_mem : 2 * Real.pi * ω ∈ Set.Ioo (α a) (α b)) :
    ∃! y₀ : ℝ, y₀ ∈ Set.Ioo a b ∧
      IsInvariantRotationalCurve (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2))
        a b ω (fun _ ↦ y₀) id := by
  have hmono : StrictMono α :=
    strictMono_of_deriv_pos fun y ↦ hβ₀.trans_le (hα_twist y)
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
    intermediate_value_Ioo hab.le hα_diff.continuous.continuousOn hω_mem
  refine ⟨y₀, ⟨hy₀_mem, isInvariantRotationalCurve_integrableTwist α hy₀_mem hy₀_eq.symm⟩, ?_⟩
  rintro y₁ ⟨_, hcurve₁⟩
  have heq₁ : 2 * Real.pi * ω = α y₁ := by
    have hx := congrArg Prod.fst (hcurve₁.conjugacy 0)
    dsimp only [id_eq] at hx
    linarith
  exact hmono.injective (heq₁.symm.trans hy₀_eq.symm)

/-- Every continuous `2π`-periodic function `u : ℝ → ℝ` is globally bounded on `ℝ`. -/
private lemma exists_norm_le_of_continuous_periodic {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : ∀ x : ℝ, u (x + 2 * Real.pi) = u x) :
    ∃ M : ℝ, ∀ y : ℝ, ‖u y‖ ≤ M := by
  have hper_nat : ∀ (n : ℕ) (y : ℝ), u (y + (n : ℝ) * (2 * Real.pi)) = u y := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : y + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (y + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [harg, hu_per, ih]
  have hper_int : ∀ (k : ℤ) (y : ℝ), u (y + (k : ℝ) * (2 * Real.pi)) = u y := by
    intro k y
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hper_nat n y
    · have h1 := hper_nat n (y - (n : ℝ) * (2 * Real.pi))
      have harg : y - (n : ℝ) * (2 * Real.pi) + (n : ℝ) * (2 * Real.pi) = y := by ring
      rw [harg] at h1
      simpa [sub_eq_add_neg, neg_mul] using h1.symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_cont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  refine ⟨M, fun y ↦ ?_⟩
  set k : ℤ := ⌊y / (2 * Real.pi)⌋
  set r : ℝ := y - (k : ℝ) * (2 * Real.pi)
  have hr_mem : r ∈ Set.Icc 0 (2 * Real.pi) := by
    have htwo_pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hfl1 : (k : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
    have hfl2 : y / (2 * Real.pi) - 1 ≤ (k : ℝ) := (Int.sub_one_lt_floor _).le
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ y := (le_div_iff₀ htwo_pi).mp hfl1
    have h2 : y - 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by
      have hdiv : (y - 2 * Real.pi) / (2 * Real.pi) ≤ (k : ℝ) := by
        rw [sub_div, div_self htwo_pi.ne']
        exact hfl2
      have := (div_le_iff₀ htwo_pi).mp hdiv
      linarith
    dsimp only [r]
    exact ⟨by linarith, by linarith⟩
  have hy_eq : y = r + (k : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
  rw [hy_eq, hper_int]
  exact hM r hr_mem

/-- **Exactness sharpness counterexample for Moser's twist theorem.** For every twist profile
`α : ℝ → ℝ`, every nonzero vertical drift `δ ≠ 0`, every strip `(a, b)`, and every rotation
number `ω`, the non-exact vertical shift `(x, y) ↦ (x + α y, y + δ)` admits no invariant
rotational curve. -/
theorem not_moser_twist_without_exactness (α : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (a b ω : ℝ) (u ψ : ℝ → ℝ) :
    ¬ IsInvariantRotationalCurve (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2 + δ)) a b ω u ψ := by
  intro hcurve
  have hstep : ∀ x : ℝ, u (ψ (x + 2 * Real.pi * ω)) = u (ψ x) + δ :=
    fun x ↦ (congrArg Prod.snd (hcurve.conjugacy x)).symm
  have hiter : ∀ n : ℕ, u (ψ ((n : ℝ) * (2 * Real.pi * ω))) = u (ψ 0) + (n : ℝ) * δ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi * ω) =
          (n : ℝ) * (2 * Real.pi * ω) + 2 * Real.pi * ω := by
        push_cast
        ring
      rw [harg, hstep, ih]
      push_cast
      ring
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_periodic
    hcurve.contDiff_graph.continuous hcurve.graph_add_two_pi
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) / |δ|)
  have hN_mul : 2 * M < (N : ℝ) * |δ| := (div_lt_iff₀ (abs_pos.mpr hδ)).mp hN
  have hval := hiter N
  have habs_eq : |(N : ℝ) * δ| = |u (ψ ((N : ℝ) * (2 * Real.pi * ω))) - u (ψ 0)| := by
    rw [hval]
    ring_nf
  have htri : |u (ψ ((N : ℝ) * (2 * Real.pi * ω))) - u (ψ 0)| ≤ 2 * M := by
    calc |u (ψ ((N : ℝ) * (2 * Real.pi * ω))) - u (ψ 0)|
        ≤ |u (ψ ((N : ℝ) * (2 * Real.pi * ω)))| + |u (ψ 0)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM _) (hM _)
      _ = 2 * M := by ring
  rw [abs_mul, Nat.abs_cast] at habs_eq
  linarith

/-- **Arbitrarily small `C^{333}` non-exact perturbations destroy all invariant curves.** For any
`C^{333}` profile `α : ℝ → ℝ`, strip `(a, b)`, and `ε₀ > 0`, there exists a map
`F : ℝ × ℝ → ℝ × ℝ` within `ε₀` of `F₀(x, y) = (x + α y, y)` in every `k`-th derivative (`k ≤ 333`)
that admits no invariant rotational curve for any `ω, u, ψ`. -/
theorem exists_arbitrarily_close_nonexact_twist_without_invariantCurve
    {α : ℝ → ℝ} (hα_cd : ContDiff ℝ 333 α) (a b : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ F : ℝ × ℝ → ℝ × ℝ,
      (∀ k ≤ 333, ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k F z -
          iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ < ε₀) ∧
      ∀ (ω : ℝ) (u ψ : ℝ → ℝ), ¬ IsInvariantRotationalCurve F a b ω u ψ := by
  set δ : ℝ := min (ε₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε₀) zero_lt_one
  set F₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + α p.2, p.2)
  set c : ℝ × ℝ := (0, δ)
  have hF₀_cd : ContDiff ℝ 333 F₀ :=
    (contDiff_fst.add (hα_cd.comp contDiff_snd)).prodMk contDiff_snd
  refine ⟨fun p ↦ F₀ p + c, ?_, ?_⟩
  · intro k hk z
    have hk_le : (k : WithTop ℕ∞) ≤ 333 := by exact_mod_cast hk
    have hfn : (fun p : ℝ × ℝ ↦ F₀ p + c) = F₀ + fun _ : ℝ × ℝ ↦ c := rfl
    have hadd : iteratedFDeriv ℝ k (F₀ + fun _ : ℝ × ℝ ↦ c) =
        iteratedFDeriv ℝ k F₀ + iteratedFDeriv ℝ k (fun _ : ℝ × ℝ ↦ c) :=
      iteratedFDeriv_add (hF₀_cd.of_le hk_le) contDiff_const
    rw [hfn, hadd, Pi.add_apply, add_sub_cancel_left]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [norm_iteratedFDeriv_zero, Prod.norm_def]
      simp only [c, norm_zero, Real.norm_eq_abs, abs_of_pos hδ_pos, max_eq_right hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    · rw [iteratedFDeriv_const_of_ne hk_pos.ne', Pi.zero_apply, norm_zero]
      exact hε₀
  · intro ω u ψ
    have heq : (fun p : ℝ × ℝ ↦ F₀ p + c) = fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2 + δ) := by
      ext p <;> simp [F₀, c]
    rw [heq]
    exact not_moser_twist_without_exactness α hδ_pos.ne' a b ω u ψ

/-- **Explicit unit-circle base case of Lazutkin's theorem.** On the counterclockwise unit
circle `unitCircleBilliard` of period `2π`, for every `ε > 0` and `τ > 1`, there exist
`γ_dio > 0` and a set `Ω_dio ⊆ Set.Ioo 0 ε ∩ diophantineRotSet γ_dio τ` of positive Lebesgue
measure such that every `ω ∈ Ω_dio` supports the circular whispering-gallery caustic
`(u ≡ π ω, ψ = id)` with grazing angles `u s < ε`. -/
theorem lazutkin_billiard_unitCircle_explicit {ε τ : ℝ} (hε : 0 < ε) (hτ : 1 < τ) :
    ∃ γ_dio > (0 : ℝ), ∃ Ω_dio : Set ℝ,
      Ω_dio ⊆ Set.Ioo 0 ε ∩ diophantineRotSet γ_dio τ ∧
      0 < volume Ω_dio ∧
      ∀ ω ∈ Ω_dio,
        IsBilliardWhisperingCurve unitCircleBilliard (2 * Real.pi) ω
          (fun _ ↦ Real.pi * ω) id ∧
        ∀ s : ℝ, (fun _ ↦ Real.pi * ω) s < ε := by
  set δ : ℝ := min (ε / (Real.pi + 1)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith [Real.pi_pos])) (by norm_num)
  obtain ⟨γ_dio, hγ_dio, hvol⟩ := exists_gamma_volume_diophantineRotSet_inter_Ioo_pos hδ_pos hτ
  refine ⟨γ_dio, hγ_dio, Set.Ioo 0 δ ∩ diophantineRotSet γ_dio τ, ?_, hvol, ?_⟩
  · intro ω ⟨hω_δ, hω_dio⟩
    have hω_lt1 : ω < ε / (Real.pi + 1) := lt_of_lt_of_le hω_δ.2 (min_le_left _ _)
    have hmul : ω * (Real.pi + 1) < ε := (lt_div_iff₀ (by linarith [Real.pi_pos])).mp hω_lt1
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    exact ⟨⟨hω_δ.1, by nlinarith [hω_δ.1]⟩, hω_dio⟩
  · intro ω ⟨hω_δ, _⟩
    have hω_lt1 : ω < ε / (Real.pi + 1) := lt_of_lt_of_le hω_δ.2 (min_le_left _ _)
    have hmul : ω * (Real.pi + 1) < ε := (lt_div_iff₀ (by linarith [Real.pi_pos])).mp hω_lt1
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hω_half : ω ∈ Set.Ioo 0 (1 / 2) :=
      ⟨hω_δ.1, lt_of_lt_of_le hω_δ.2 (min_le_right _ _)⟩
    exact ⟨isBilliardWhisperingCurve_unitCircle hω_half, fun _ ↦ by nlinarith [hω_δ.1]⟩

/-- **Negative sharpness witness for whispering-gallery caustics.** No constant curve admits an
invariant whispering-gallery caustic. -/
theorem not_isBilliardWhisperingCurve_const (c : EuclideanSpace ℝ (Fin 2))
    (L ω : ℝ) (u ψ : ℝ → ℝ) :
    ¬ IsBilliardWhisperingCurve (fun _ ↦ c) L ω u ψ := by
  intro h
  exact (h.2.2.2.2.2.2 0).2.2.1 rfl

end BaseCasesAndSharpness

/-! ### Moser's twist theorem and Lazutkin's caustic theorem (`@[megatheorem_corollary]`) -/

section Megatheorems

/-- Every `(γ, τ)`-Diophantine rotation number is irrational. -/
private lemma irrational_of_isDiophantineRotNum {ω γ τ : ℝ}
    (hω : IsDiophantineRotNum ω γ τ) : Irrational ω := by
  intro ⟨q, hq⟩
  have hden_pos : 1 ≤ q.den := Nat.succ_le_of_lt q.pos
  have hbound := hω.2.2 q.num q.den hden_pos
  have hq_eq : (q.num : ℝ) / (q.den : ℝ) = ω := by
    rw [← hq, Rat.cast_def]
  rw [hq_eq, sub_self, abs_zero] at hbound
  have hpos : 0 < γ / (q.den : ℝ) ^ (τ + 1) :=
    div_pos hω.1 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos) _)
  linarith

/-- Dividing a `(γ, τ')`-Diophantine rotation number by a positive integer `N ≥ 1` yields a
`(γ / N, τ)`-Diophantine rotation number for any `τ ≥ τ'`. -/
private lemma isDiophantineRotNum_div_nat {Ω γ τ' τ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hτ' : τ' ≤ τ) (hΩ : IsDiophantineRotNum Ω γ τ') :
    IsDiophantineRotNum (Ω / (N : ℝ)) (γ / (N : ℝ)) τ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  refine ⟨div_pos hΩ.1 hN_pos, lt_of_lt_of_le hΩ.2.1 hτ', fun p q hq ↦ ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hbd := hΩ.2.2 (p * (N : ℤ)) q hq
  have hrpow : (q : ℝ) ^ (τ' + 1) ≤ (q : ℝ) ^ (τ + 1) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
  have hdiv_rpow : γ / (q : ℝ) ^ (τ + 1) ≤ γ / (q : ℝ) ^ (τ' + 1) :=
    div_le_div_of_nonneg_left hΩ.1.le (Real.rpow_pos_of_pos hq_pos _) hrpow
  have hstep : γ / (N : ℝ) / (q : ℝ) ^ (τ + 1) ≤
      |Ω - ((p * (N : ℤ) : ℤ) : ℝ) / (q : ℝ)| / (N : ℝ) := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (hdiv_rpow.trans hbd) hN_pos.le
  have habs_eq : |Ω - ((p * (N : ℤ) : ℤ) : ℝ) / (q : ℝ)| / (N : ℝ) =
      |Ω / (N : ℝ) - (p : ℝ) / (q : ℝ)| := by
    have hinner : (Ω - ((p * (N : ℤ) : ℤ) : ℝ) / (q : ℝ)) / (N : ℝ) =
        Ω / (N : ℝ) - (p : ℝ) / (q : ℝ) := by
      push_cast
      field_simp [hN_pos.ne', hq_pos.ne']
    rw [← hinner, abs_div, abs_of_pos hN_pos]
  rwa [habs_eq] at hstep

/-- **Moser's differentiable twist theorem** (J. Moser, *On invariant curves of area-preserving
mappings of an annulus*, *Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II* (1962), 1–20,
Theorem 1; H. Rüssmann, *Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II* (1970), 67–105,
Hauptsatz): for every $C^{333}$ integrable monotone twist profile
$\alpha : \mathbb{R} \to \mathbb{R}$ with $\alpha'(y) \ge \beta_0 > 0$, every strip $a < b$, and
every $(\gamma, \tau)$-Diophantine rotation number $\omega$ with $1 < \tau \le 3/2$ satisfying
$2\pi\omega \in (\alpha(a + (b - a)/4), \alpha(b - (b - a)/4))$, there exists $\varepsilon_0 > 0$
such that every $C^{333}$ exact monotone twist map $(F, S)$ within $\varepsilon_0$ of
$(x, y) \mapsto (x + \alpha(y), y)$ in $C^{333}$ on $\mathbb{R} \times [a, b]$ admits a $C^1$
invariant rotational curve of rotation number $\omega$ in $\mathbb{R} \times (a, b)$, and the
union of $(\gamma_{\mathrm{dio}}, \tau)$-Diophantine invariant rotational curves of $F$ in
$[0, 2\pi] \times [a, b]$ has strictly positive two-dimensional Lebesgue measure for some
$\gamma_{\mathrm{dio}} > 0$.
-/
@[megatheorem_corollary]
theorem moser_differentiable_twist_theorem
    {α : ℝ → ℝ} {β₀ a b γ τ ω : ℝ}
    (hβ₀ : 0 < β₀)
    (hα_cd : ContDiff ℝ 333 α)
    (hα_twist : ∀ y : ℝ, β₀ ≤ deriv α y)
    (hab : a < b)
    (hγ : 0 < γ)
    (hτ : 1 < τ)
    (hτ_le : τ ≤ 3 / 2)
    (hω_dio : IsDiophantineRotNum ω γ τ)
    (hω_mem : 2 * Real.pi * ω ∈ Set.Ioo (α (a + (b - a) / 4)) (α (b - (b - a) / 4))) :
    ∃ ε₀ > (0 : ℝ),
      ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ),
        IsExactMonotoneTwistMap F S β₀ →
        ContDiff ℝ 333 F →
        (∀ k ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a b,
          ‖iteratedFDeriv ℝ k F z -
            iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ < ε₀) →
        (∃ u ψ : ℝ → ℝ, IsInvariantRotationalCurve F a b ω u ψ) ∧
        ∃ γ_dio > (0 : ℝ),
          0 < volume ((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
            diophantineRotationalCurveUnion F a b γ_dio τ) := by
  obtain ⟨ε₀, hε₀, hmoser⟩ :=
    PaperLib.Dynamics.Billiard.moser_differentiable_twist_theorem_uniform
      hβ₀ hα_cd hα_twist hab hγ hτ hτ_le
  refine ⟨ε₀, hε₀, fun F S hF hF_cd hclose ↦ ?_⟩
  obtain ⟨hcurves, hvol⟩ := hmoser F S hF hF_cd hclose
  exact ⟨hcurves ω hω_dio hω_mem, hvol⟩

/-- **Lazutkin's theorem on whispering-gallery caustics** (V. F. Lazutkin, *The existence of
caustics for a billiard problem in a convex domain*, *Izv. Akad. Nauk SSSR Ser. Mat.* 37 (1973),
186–216; English transl. *Math. USSR-Izv.* 7 (1973), 185–214, Theorem 1): for every smooth strictly
convex planar billiard curve
$\gamma$ of period $L > 0$, every grazing-angle threshold $\varepsilon > 0$, and every Diophantine
exponent $\tau > 1$, there exist $\gamma_{\mathrm{dio}} > 0$ and a subset
$\Omega_{\mathrm{dio}} \subseteq (0, \varepsilon) \cap \mathcal{D}(\gamma_{\mathrm{dio}}, \tau)$
of strictly positive one-dimensional Lebesgue measure such that every rotation number
$\omega \in \Omega_{\mathrm{dio}}$ supports a $C^1$ invariant whispering-gallery caustic $(u, \psi)$
for the billiard ball map of $\gamma$ with grazing angles $u(s) < \varepsilon$.
-/
@[megatheorem_corollary]
theorem lazutkin_billiard_whispering_gallery_caustics
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L ε τ : ℝ}
    (hγ : IsStrictlyConvexBilliardCurve γ L)
    (hε : 0 < ε)
    (hτ : 1 < τ) :
    ∃ γ_dio > (0 : ℝ), ∃ Ω_dio : Set ℝ,
      Ω_dio ⊆ Set.Ioo 0 ε ∩ diophantineRotSet γ_dio τ ∧
      0 < volume Ω_dio ∧
      ∀ ω ∈ Ω_dio, ∃ u ψ : ℝ → ℝ,
        IsBilliardWhisperingCurve γ L ω u ψ ∧ ∀ s : ℝ, u s < ε := by
  set τ' : ℝ := min τ (3 / 2)
  have hτ' : 1 < τ' := lt_min hτ (by norm_num)
  have hτ'_le : τ' ≤ 3 / 2 := min_le_right _ _
  have hτ'_le_τ : τ' ≤ τ := min_le_left _ _
  obtain ⟨α_sqrt, hα_cd, hα_lo, hα_eq, hred⟩ :=
    PaperLib.Dynamics.Billiard.exists_global_twist_reduction_of_billiard hγ hε
  obtain ⟨γ₁, hγ₁, hvol_D⟩ :=
    exists_gamma_volume_diophantineRotSet_inter_Icc_pos (by norm_num : (3 / 2 : ℝ) < 7 / 4) hτ'
  obtain ⟨ε₀, hε₀, hmoser⟩ :=
    PaperLib.Dynamics.Billiard.moser_differentiable_twist_theorem_uniform
      (α := α_sqrt) (β₀ := 1 / 4) (a := 1) (b := 4) (γ := γ₁) (τ := τ')
      (by norm_num) (hα_cd.of_le (by simp)) hα_lo (by norm_num) hγ₁ hτ' hτ'_le
  obtain ⟨N, F_glob, S_glob, hN_ge1, h2N_lt, hExact, hFg_cd, hFg_close, hpull⟩ := hred ε₀ hε₀
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN_ge1)
  obtain ⟨hcurves, _⟩ := hmoser F_glob S_glob hExact hFg_cd hFg_close
  set D : Set ℝ := Set.Icc (3 / 2 : ℝ) (7 / 4) ∩ diophantineRotSet γ₁ τ'
  set γ_dio : ℝ := γ₁ / (N : ℝ)
  set Ω_dio : Set ℝ := (fun Ω : ℝ ↦ Ω / (N : ℝ)) '' D
  have hγ_dio : 0 < γ_dio := div_pos hγ₁ hN_pos
  have hΩ_sub : Ω_dio ⊆ Set.Ioo 0 ε ∩ diophantineRotSet γ_dio τ := by
    rintro _ ⟨Ω, ⟨hΩ_Icc, hΩ_dio⟩, rfl⟩
    refine ⟨⟨div_pos (by linarith [hΩ_Icc.1]) hN_pos, ?_⟩,
      isDiophantineRotNum_div_nat hN_ge1 hτ'_le_τ hΩ_dio⟩
    exact (div_lt_div_of_pos_right (by linarith [hΩ_Icc.2] : Ω < 2) hN_pos).trans h2N_lt
  have hΩ_vol : 0 < volume Ω_dio := by
    have himg : Ω_dio = (fun ω : ℝ ↦ (N : ℝ) * ω) ⁻¹' D := by
      ext ω
      simp only [Ω_dio, Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hω ↦ ⟨(N : ℝ) * ω, hω, mul_div_cancel_left₀ ω hN_pos.ne'⟩⟩
      rintro ⟨Ω, hΩ, rfl⟩
      rwa [mul_div_cancel₀ Ω hN_pos.ne']
    rw [himg, Real.volume_preimage_mul_left hN_pos.ne']
    have habs : |(N : ℝ)⁻¹| = (N : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr hN_pos)
    rw [habs]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hN_pos)).ne' hvol_D.ne'
  refine ⟨γ_dio, hγ_dio, Ω_dio, hΩ_sub, hΩ_vol, ?_⟩
  rintro _ ⟨Ω, ⟨hΩ_Icc, hΩ_dio⟩, rfl⟩
  have hΩ_mem : 2 * Real.pi * Ω ∈
      Set.Ioo (α_sqrt (1 + (4 - 1) / 4)) (α_sqrt (4 - (4 - 1) / 4)) := by
    have hlo_eq : α_sqrt (1 + (4 - 1) / 4) = 2 * Real.pi * √(7 / 4 : ℝ) := by
      have harg : (1 : ℝ) + (4 - 1) / 4 = 7 / 4 := by norm_num
      rw [harg]
      exact hα_eq (7 / 4) (by constructor <;> norm_num)
    have hhi_eq : α_sqrt (4 - (4 - 1) / 4) = 2 * Real.pi * √(13 / 4 : ℝ) := by
      have harg : (4 : ℝ) - (4 - 1) / 4 = 13 / 4 := by norm_num
      rw [harg]
      exact hα_eq (13 / 4) (by constructor <;> norm_num)
    rw [hlo_eq, hhi_eq]
    have hΩ_pos : 0 < Ω := by linarith [hΩ_Icc.1]
    have hlt_lo : √(7 / 4 : ℝ) < Ω := by
      have hsq : (7 / 4 : ℝ) < Ω ^ 2 := by nlinarith [hΩ_Icc.1]
      have := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq hΩ_pos.le] at this
    have hlt_hi : Ω < √(13 / 4 : ℝ) := by
      have hsq : Ω ^ 2 < (13 / 4 : ℝ) := by nlinarith [hΩ_Icc.2]
      have := Real.sqrt_lt_sqrt (sq_nonneg Ω) hsq
      rwa [Real.sqrt_sq hΩ_pos.le] at this
    exact ⟨mul_lt_mul_of_pos_left hlt_lo Real.two_pi_pos,
      mul_lt_mul_of_pos_left hlt_hi Real.two_pi_pos⟩
  obtain ⟨u, ψ, hcurve⟩ := hcurves Ω hΩ_dio hΩ_mem
  exact hpull Ω u ψ (irrational_of_isDiophantineRotNum hΩ_dio) hcurve

end Megatheorems

/-! ### Derived `@[megatheorem_corollary]` consequences -/

section Corollaries

/-- **Persistence of a Diophantine invariant rotational curve under Moser perturbations.**
Under the hypotheses of `moser_differentiable_twist_theorem` (`1 < τ ≤ 3/2`), every sufficiently
`C^{333}`-close exact monotone twist map `F` possesses a `C¹` invariant rotational curve `(u, ψ)`
of rotation number `ω` inside `ℝ × (a, b)`. -/
@[megatheorem_corollary]
theorem exists_isInvariantRotationalCurve_of_moser_perturbation
    {α : ℝ → ℝ} {β₀ a b γ τ ω : ℝ}
    (hβ₀ : 0 < β₀)
    (hα_cd : ContDiff ℝ 333 α)
    (hα_twist : ∀ y : ℝ, β₀ ≤ deriv α y)
    (hab : a < b)
    (hω_dio : IsDiophantineRotNum ω γ τ)
    (hτ_le : τ ≤ 3 / 2)
    (hω_mem : 2 * Real.pi * ω ∈ Set.Ioo (α (a + (b - a) / 4)) (α (b - (b - a) / 4))) :
    ∃ ε₀ > (0 : ℝ),
      ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ),
        IsExactMonotoneTwistMap F S β₀ →
        ContDiff ℝ 333 F →
        (∀ k ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a b,
          ‖iteratedFDeriv ℝ k F z -
            iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ < ε₀) →
        ∃ u ψ : ℝ → ℝ, IsInvariantRotationalCurve F a b ω u ψ := by
  obtain ⟨ε₀, hε₀, hmoser⟩ := moser_differentiable_twist_theorem
    hβ₀ hα_cd hα_twist hab hω_dio.gamma_pos hω_dio.one_lt_tau hτ_le hω_dio hω_mem
  exact ⟨ε₀, hε₀, fun F S hF hF_cd hclose ↦ (hmoser F S hF hF_cd hclose).1⟩

/-- **Positive 2D Lebesgue measure of invariant rotational curves under Moser perturbations.**
Under the hypotheses of `moser_differentiable_twist_theorem` (`1 < τ ≤ 3/2`), for every
sufficiently `C^{333}`-close exact monotone twist perturbation `F` of an integrable monotone twist
map, the union of all invariant rotational curves of `F` in `[0, 2π] × [a, b]` has strictly
positive two-dimensional Lebesgue measure. -/
@[megatheorem_corollary]
theorem volume_invariantRotationalCurveUnion_pos_of_moser_perturbation
    {α : ℝ → ℝ} {β₀ a b γ τ ω : ℝ}
    (hβ₀ : 0 < β₀)
    (hα_cd : ContDiff ℝ 333 α)
    (hα_twist : ∀ y : ℝ, β₀ ≤ deriv α y)
    (hab : a < b)
    (hω_dio : IsDiophantineRotNum ω γ τ)
    (hτ_le : τ ≤ 3 / 2)
    (hω_mem : 2 * Real.pi * ω ∈ Set.Ioo (α (a + (b - a) / 4)) (α (b - (b - a) / 4))) :
    ∃ ε₀ > (0 : ℝ),
      ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ),
        IsExactMonotoneTwistMap F S β₀ →
        ContDiff ℝ 333 F →
        (∀ k ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a b,
          ‖iteratedFDeriv ℝ k F z -
            iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ < ε₀) →
        0 < volume ((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
          invariantRotationalCurveUnion F a b) := by
  obtain ⟨ε₀, hε₀, hmoser⟩ := moser_differentiable_twist_theorem
    hβ₀ hα_cd hα_twist hab hω_dio.gamma_pos hω_dio.one_lt_tau hτ_le hω_dio hω_mem
  refine ⟨ε₀, hε₀, fun F S hF hF_cd hclose ↦ ?_⟩
  obtain ⟨γ_dio, _, hpos⟩ := (hmoser F S hF hF_cd hclose).2
  exact hpos.trans_le (measure_mono (Set.inter_subset_inter_right _
    (diophantineRotationalCurveUnion_subset_invariantRotationalCurveUnion F a b γ_dio τ)))

/-- **Nonemptiness of invariant rotational curves in `[0, 2π] × [a, b]` under Moser perturbations
(`1 < τ ≤ 3/2`).** -/
@[megatheorem_corollary]
theorem nonempty_invariantRotationalCurveUnion_of_moser_perturbation
    {α : ℝ → ℝ} {β₀ a b γ τ ω : ℝ}
    (hβ₀ : 0 < β₀)
    (hα_cd : ContDiff ℝ 333 α)
    (hα_twist : ∀ y : ℝ, β₀ ≤ deriv α y)
    (hab : a < b)
    (hω_dio : IsDiophantineRotNum ω γ τ)
    (hτ_le : τ ≤ 3 / 2)
    (hω_mem : 2 * Real.pi * ω ∈ Set.Ioo (α (a + (b - a) / 4)) (α (b - (b - a) / 4))) :
    ∃ ε₀ > (0 : ℝ),
      ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ),
        IsExactMonotoneTwistMap F S β₀ →
        ContDiff ℝ 333 F →
        (∀ k ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a b,
          ‖iteratedFDeriv ℝ k F z -
            iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ < ε₀) →
        ((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
          invariantRotationalCurveUnion F a b).Nonempty := by
  obtain ⟨ε₀, hε₀, hvol⟩ := volume_invariantRotationalCurveUnion_pos_of_moser_perturbation
    hβ₀ hα_cd hα_twist hab hω_dio hτ_le hω_mem
  exact ⟨ε₀, hε₀, fun F S hF hF_cd hclose ↦
    nonempty_of_measure_ne_zero (hvol F S hF hF_cd hclose).ne'⟩

/-- **Existence of Diophantine whispering-gallery caustics near the boundary of any strictly convex
smooth planar billiard.** For every `IsStrictlyConvexBilliardCurve γ L`, `ε > 0`, and `τ > 1`,
there exist `γ_dio > 0`, a `(γ_dio, τ)`-Diophantine rotation number `ω ∈ (0, ε)`, and an
invariant whispering-gallery caustic `(u, ψ)` of rotation number `ω` with `u s < ε`. -/
@[megatheorem_corollary]
theorem exists_diophantine_billiardWhisperingCurve_of_strictlyConvex
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L ε τ : ℝ}
    (hγ : IsStrictlyConvexBilliardCurve γ L)
    (hε : 0 < ε)
    (hτ : 1 < τ) :
    ∃ (γ_dio ω : ℝ) (u ψ : ℝ → ℝ),
      0 < γ_dio ∧ ω ∈ Set.Ioo 0 ε ∧ IsDiophantineRotNum ω γ_dio τ ∧
        IsBilliardWhisperingCurve γ L ω u ψ ∧ ∀ s : ℝ, u s < ε := by
  obtain ⟨γ_dio, hγ_dio, Ω_dio, hΩ_sub, hΩ_vol, hΩ_caustics⟩ :=
    lazutkin_billiard_whispering_gallery_caustics hγ hε hτ
  obtain ⟨ω, hω_mem⟩ := nonempty_of_measure_ne_zero hΩ_vol.ne'
  obtain ⟨hω_Ioo, hω_dio⟩ := hΩ_sub hω_mem
  obtain ⟨u, ψ, hcurve, hu_lt⟩ := hΩ_caustics ω hω_mem
  exact ⟨γ_dio, ω, u, ψ, hγ_dio, hω_Ioo, hω_dio, hcurve, hu_lt⟩

/-- **Existence of whispering-gallery caustics arbitrarily close to the billiard boundary.** Every
strictly convex `C^∞` planar billiard admits invariant whispering-gallery caustics with
arbitrarily small rotation number `ω ∈ (0, ε)` and grazing angle `u(s) < ε`. -/
@[megatheorem_corollary]
theorem exists_billiardWhisperingCurve_near_boundary
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L ε : ℝ}
    (hγ : IsStrictlyConvexBilliardCurve γ L)
    (hε : 0 < ε) :
    ∃ (ω : ℝ) (u ψ : ℝ → ℝ),
      ω ∈ Set.Ioo 0 ε ∧ IsBilliardWhisperingCurve γ L ω u ψ ∧ ∀ s : ℝ, u s < ε := by
  obtain ⟨_, ω, u, ψ, _, hω_Ioo, _, hcurve, hu_lt⟩ :=
    exists_diophantine_billiardWhisperingCurve_of_strictlyConvex hγ hε one_lt_two
  exact ⟨ω, u, ψ, hω_Ioo, hcurve, hu_lt⟩

end Corollaries

end Dynamics

end
