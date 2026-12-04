module

public import PaperLib.Analysis.InnerProductSpace.AlternatingProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Friedrichs Cosine, Friedrichs Angle, and Cross-Coupling Factor of Subspaces

For two subspaces $U, V$ of a real or complex inner product space $E$, let $I = U \cap V$ be their
intersection and let $U_0 = U \cap I^\perp$ and $V_0 = V \cap I^\perp$ be the reduced subspaces
obtained by removing exact overlap. The **Friedrichs cosine** $c_F(U, V) \in [0, 1]$ is the
supremum of $\|\langle u, v \rangle\|$ over unit vectors $u \in U_0$ and $v \in V_0$ (equal to $0$
when either reduced subspace is trivial), the **Friedrichs angle** is
$\theta_F(U, V) = \arccos c_F(U, V) \in [0, \pi / 2]$, and the **Friedrichs cross-coupling factor**
is $\chi_\times(U, V) = \sqrt{(1 + c_F(U, V)) / (1 - c_F(U, V))}$.

## Main declarations

* `Submodule.reducedLeft`: the overlap-removed subspace $U \cap (U \cap V)^\perp$, together with
  disjointness `(U.reducedLeft V) ⊓ (V.reducedLeft U) = ⊥` and idempotency under repeated
  reduction.
* `Submodule.friedrichsCosine`: the Friedrichs cosine $c_F(U, V)$, its unit-ball supremum
  characterization, symmetry, bounds $0 \le c_F(U, V) \le 1$, vanishing under inclusion or
  orthogonality, invariance under overlap removal and linear isometric equivalences, operator-norm
  identity $c_F(U, V) = \|P_{U_0} P_{V_0}\|$, and finite-dimensional strict inequality
  $c_F(U, V) < 1$.
* `Submodule.friedrichsAngle`, `Submodule.friedrichsCrossFactor`: the Friedrichs angle
  $\theta_F(U, V) = \arccos c_F(U, V)$ and cross-coupling factor
  $\chi_\times(U, V) = \sqrt{(1 + c_F) / (1 - c_F)} = \cot(\theta_F / 2)$.
* `Submodule.one_sub_friedrichsCosine_mul_norm_sq_le_re_inner_add_starProjection`,
  `Submodule.re_inner_add_starProjection_le_one_add_friedrichsCosine_mul_norm_sq`: sharp Rayleigh
  sandwich bounds for the projector sum $P_U + P_V$ on $U + V$.
* `Submodule.planarHorizontalLine`, `Submodule.planarTiltedLine`: concrete two-dimensional
  witnesses realizing $c_F = \cos \theta$ for every $\theta \in (0, \pi / 2]$.
-/

@[expose] public section

noncomputable section

namespace Submodule

open ContinuousLinearMap
open scoped InnerProductSpace

/-! ### 1. Overlap-Reduced Subspaces -/

section ReducedSubspace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The overlap-reduced subspace $U \cap (U \cap V)^\perp$ obtained by removing the exact common
intersection $U \cap V$ from $U$. -/
def reducedLeft (U V : Submodule 𝕜 E) : Submodule 𝕜 E :=
  U ⊓ (U ⊓ V)ᗮ

/-- Definitional expansion of `Submodule.reducedLeft`. -/
theorem reducedLeft_def (U V : Submodule 𝕜 E) :
    U.reducedLeft V = U ⊓ (U ⊓ V)ᗮ := rfl

/-- Membership characterization for `Submodule.reducedLeft`. -/
@[simp, grind =]
theorem mem_reducedLeft_iff {U V : Submodule 𝕜 E} {x : E} :
    x ∈ U.reducedLeft V ↔ x ∈ U ∧ x ∈ (U ⊓ V)ᗮ := Iff.rfl

/-- `U.reducedLeft V` is contained in `U`. -/
theorem reducedLeft_le (U V : Submodule 𝕜 E) : U.reducedLeft V ≤ U :=
  inf_le_left

/-- `U.reducedLeft V` is orthogonal to `U ⊓ V`. -/
theorem reducedLeft_le_orthogonal_inf (U V : Submodule 𝕜 E) :
    U.reducedLeft V ≤ (U ⊓ V)ᗮ :=
  inf_le_right

/-- The reduced subspaces `U.reducedLeft V` and `V.reducedLeft U` have trivial intersection. -/
@[simp]
theorem reducedLeft_inf_reducedLeft_symm (U V : Submodule 𝕜 E) :
    U.reducedLeft V ⊓ V.reducedLeft U = ⊥ := by
  ext x
  simp only [mem_inf, mem_reducedLeft_iff, mem_bot]
  refine ⟨fun ⟨⟨hxU, hxOrth⟩, ⟨hxV, _⟩⟩ ↦ ?_, fun hx ↦ by subst hx; simp⟩
  have hmem : x ∈ (U ⊓ V) ⊓ (U ⊓ V)ᗮ := ⟨⟨hxU, hxV⟩, hxOrth⟩
  rwa [(U ⊓ V).inf_orthogonal_eq_bot, mem_bot] at hmem

/-- When `U ⊓ V = ⊥`, `U.reducedLeft V` equals `U`. -/
theorem reducedLeft_eq_self_of_disjoint {U V : Submodule 𝕜 E} (h : U ⊓ V = ⊥) :
    U.reducedLeft V = U := by
  ext x
  simp [mem_reducedLeft_iff, h]

/-- Reducing a subspace against itself yields `⊥`. -/
@[simp]
theorem reducedLeft_self (U : Submodule 𝕜 E) : U.reducedLeft U = ⊥ := by
  rw [reducedLeft_def, inf_idem, U.inf_orthogonal_eq_bot]

/-- Reducing `⊥` against any subspace yields `⊥`. -/
@[simp]
theorem reducedLeft_bot_left (V : Submodule 𝕜 E) :
    (⊥ : Submodule 𝕜 E).reducedLeft V = ⊥ := by
  simp [reducedLeft_def]

/-- Reducing `U` against `⊥` leaves `U` unchanged. -/
@[simp]
theorem reducedLeft_bot_right (U : Submodule 𝕜 E) : U.reducedLeft ⊥ = U :=
  reducedLeft_eq_self_of_disjoint (by simp)

/-- If `U ≤ V`, then `U.reducedLeft V = ⊥`. -/
theorem reducedLeft_of_le {U V : Submodule 𝕜 E} (h : U ≤ V) : U.reducedLeft V = ⊥ := by
  rw [reducedLeft_def, inf_eq_left.mpr h, U.inf_orthogonal_eq_bot]

/-- The common intersection `U ⊓ V` is orthogonal to `U.reducedLeft V`. -/
theorem isOrtho_inf_reducedLeft (U V : Submodule 𝕜 E) :
    U ⊓ V ⟂ U.reducedLeft V :=
  (isOrtho_orthogonal_right (U ⊓ V)).mono le_rfl (reducedLeft_le_orthogonal_inf U V)

/-- Reducing an already overlap-reduced pair leaves `U.reducedLeft V` unchanged. -/
@[simp]
theorem reducedLeft_reduced (U V : Submodule 𝕜 E) :
    (U.reducedLeft V).reducedLeft (V.reducedLeft U) = U.reducedLeft V :=
  reducedLeft_eq_self_of_disjoint (reducedLeft_inf_reducedLeft_symm U V)

end ReducedSubspace

/-! ### 2. Friedrichs Cosine, Angle, and Cross-Coupling Factor -/

section FriedrichsDefinitions

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private def friedrichsUnitSphereSet (U V : Submodule 𝕜 E) : Set ℝ :=
  {r : ℝ | ∃ u ∈ U.reducedLeft V, ∃ v ∈ V.reducedLeft U,
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = ‖⟪u, v⟫_𝕜‖}

private def friedrichsUnitBallSet (U V : Submodule 𝕜 E) : Set ℝ :=
  {r : ℝ | ∃ u ∈ U.reducedLeft V, ∃ v ∈ V.reducedLeft U,
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖⟪u, v⟫_𝕜‖}

private theorem zero_mem_friedrichsUnitBallSet (U V : Submodule 𝕜 E) :
    (0 : ℝ) ∈ friedrichsUnitBallSet U V :=
  ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp⟩

private theorem bddAbove_friedrichsUnitBallSet (U V : Submodule 𝕜 E) :
    BddAbove (friedrichsUnitBallSet U V) := by
  refine ⟨1, ?_⟩
  rintro r ⟨u, -, v, -, hu, hv, rfl⟩
  exact (norm_inner_le_norm u v).trans (by nlinarith [norm_nonneg u, norm_nonneg v])

private theorem bddAbove_friedrichsUnitSphereSet (U V : Submodule 𝕜 E) :
    BddAbove (friedrichsUnitSphereSet U V) := by
  refine (bddAbove_friedrichsUnitBallSet U V).mono ?_
  rintro r ⟨u, hu, v, hv, hnu, hnv, rfl⟩
  exact ⟨u, hu, v, hv, hnu.le, hnv.le, rfl⟩

private theorem exists_unit_of_ne_bot {S : Submodule 𝕜 E} (hS : S ≠ ⊥) :
    ∃ u ∈ S, ‖u‖ = 1 := by
  obtain ⟨x, hxS, hx0⟩ := S.exists_mem_ne_zero_of_ne_bot hS
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, S.smul_mem _ hxS, ?_⟩
  simp [norm_smul, inv_mul_cancel₀ hxn.ne']

/-- The **Friedrichs cosine** $c_F(U, V) \in [0, 1]$ between two subspaces $U, V \subseteq E$,
defined as $\sup\{\|\langle u, v \rangle_{\mathbb{K}}\| : u \in U \cap (U \cap V)^\perp,\,
v \in V \cap (U \cap V)^\perp,\, \|u\| = \|v\| = 1\}$ when both reduced subspaces are nontrivial,
and $0$ when either reduced subspace is trivial. -/
def friedrichsCosine (U V : Submodule 𝕜 E) : ℝ := by
  classical
  exact if U.reducedLeft V = ⊥ ∨ V.reducedLeft U = ⊥ then 0
    else sSup {r : ℝ | ∃ u ∈ U.reducedLeft V, ∃ v ∈ V.reducedLeft U,
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = ‖⟪u, v⟫_𝕜‖}

/-- Definitional expansion of `Submodule.friedrichsCosine`. -/
theorem friedrichsCosine_def (U V : Submodule 𝕜 E) :
    U.friedrichsCosine V = by
      classical
      exact if U.reducedLeft V = ⊥ ∨ V.reducedLeft U = ⊥ then 0
        else sSup {r : ℝ | ∃ u ∈ U.reducedLeft V, ∃ v ∈ V.reducedLeft U,
          ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = ‖⟪u, v⟫_𝕜‖} := rfl

/-- Real inner-product formula for `Submodule.friedrichsCosine` using `|⟪u, v⟫_ℝ|`. -/
theorem friedrichsCosine_real_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U V : Submodule ℝ H) :
    U.friedrichsCosine V = by
      classical
      exact if U.reducedLeft V = ⊥ ∨ V.reducedLeft U = ⊥ then 0
        else sSup {r : ℝ | ∃ u ∈ U.reducedLeft V, ∃ v ∈ V.reducedLeft U,
          ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ|} := by
  simp only [friedrichsCosine_def, Real.norm_eq_abs]

/-- The **Friedrichs angle** $\theta_F(U, V) = \arccos c_F(U, V) \in [0, \pi / 2]$ between two
subspaces $U, V \subseteq E$. -/
def friedrichsAngle (U V : Submodule 𝕜 E) : ℝ :=
  Real.arccos (U.friedrichsCosine V)

/-- Definitional expansion of `Submodule.friedrichsAngle`. -/
theorem friedrichsAngle_def (U V : Submodule 𝕜 E) :
    U.friedrichsAngle V = Real.arccos (U.friedrichsCosine V) := rfl

/-- The **Friedrichs cross-coupling factor**
$\chi_\times(U, V) = \sqrt{(1 + c_F(U, V)) / (1 - c_F(U, V))}$ associated with two subspaces
$U, V \subseteq E$. -/
def friedrichsCrossFactor (U V : Submodule 𝕜 E) : ℝ :=
  Real.sqrt ((1 + U.friedrichsCosine V) / (1 - U.friedrichsCosine V))

/-- Definitional expansion of `Submodule.friedrichsCrossFactor`. -/
theorem friedrichsCrossFactor_def (U V : Submodule 𝕜 E) :
    U.friedrichsCrossFactor V =
      Real.sqrt ((1 + U.friedrichsCosine V) / (1 - U.friedrichsCosine V)) := rfl

/-- `Submodule.friedrichsCosine` vanishes when `U.reducedLeft V = ⊥`. -/
theorem friedrichsCosine_of_reducedLeft_eq_bot_left {U V : Submodule 𝕜 E}
    (h : U.reducedLeft V = ⊥) : U.friedrichsCosine V = 0 := by
  classical
  rw [friedrichsCosine_def, ite_eq_left (Or.inl h)]

/-- `Submodule.friedrichsCosine` vanishes when `V.reducedLeft U = ⊥`. -/
theorem friedrichsCosine_of_reducedLeft_eq_bot_right {U V : Submodule 𝕜 E}
    (h : V.reducedLeft U = ⊥) : U.friedrichsCosine V = 0 := by
  classical
  rw [friedrichsCosine_def, ite_eq_left (Or.inr h)]

/-- Unconditional unit-ball supremum representation of `Submodule.friedrichsCosine`. -/
theorem friedrichsCosine_eq_sSup_unitBall (U V : Submodule 𝕜 E) :
    U.friedrichsCosine V =
      sSup {r : ℝ | ∃ u ∈ U.reducedLeft V, ∃ v ∈ V.reducedLeft U,
        ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖⟪u, v⟫_𝕜‖} := by
  classical
  change U.friedrichsCosine V = sSup (friedrichsUnitBallSet U V)
  rw [friedrichsCosine_def]
  split_ifs with hbot
  · symm
    refine le_antisymm ?_ (le_csSup (bddAbove_friedrichsUnitBallSet U V)
      (zero_mem_friedrichsUnitBallSet U V))
    refine csSup_le ⟨0, zero_mem_friedrichsUnitBallSet U V⟩ ?_
    rintro r ⟨u, hu, v, hv, -, -, rfl⟩
    rcases hbot with hU | hV
    · rw [hU, mem_bot] at hu; simp [hu]
    · rw [hV, mem_bot] at hv; simp [hv]
  · push Not at hbot
    obtain ⟨u₀, hu₀, hnu₀⟩ := exists_unit_of_ne_bot hbot.1
    obtain ⟨v₀, hv₀, hnv₀⟩ := exists_unit_of_ne_bot hbot.2
    have hmem₀ : ‖⟪u₀, v₀⟫_𝕜‖ ∈ friedrichsUnitSphereSet U V :=
      ⟨u₀, hu₀, v₀, hv₀, hnu₀, hnv₀, rfl⟩
    have hneS : (friedrichsUnitSphereSet U V).Nonempty := ⟨‖⟪u₀, v₀⟫_𝕜‖, hmem₀⟩
    have hsSup_nn : 0 ≤ sSup (friedrichsUnitSphereSet U V) :=
      (norm_nonneg _).trans (le_csSup (bddAbove_friedrichsUnitSphereSet U V) hmem₀)
    refine le_antisymm ?_ ?_
    · refine csSup_le hneS ?_
      rintro r ⟨u, hu, v, hv, hnu, hnv, rfl⟩
      exact le_csSup (bddAbove_friedrichsUnitBallSet U V) ⟨u, hu, v, hv, hnu.le, hnv.le, rfl⟩
    · refine csSup_le ⟨0, zero_mem_friedrichsUnitBallSet U V⟩ ?_
      rintro r ⟨u, hu, v, hv, hnu, hnv, rfl⟩
      by_cases hu0 : u = 0
      · subst hu0; rw [inner_zero_left, norm_zero]; exact hsSup_nn
      by_cases hv0 : v = 0
      · subst hv0; rw [inner_zero_right, norm_zero]; exact hsSup_nn
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u' : E := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
      let v' : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
      have hu'_mem : u' ∈ U.reducedLeft V := Submodule.smul_mem _ _ hu
      have hv'_mem : v' ∈ V.reducedLeft U := Submodule.smul_mem _ _ hv
      have hu'_norm : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hupos.ne']
      have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ hvpos.ne']
      have hmem : ‖⟪u', v'⟫_𝕜‖ ∈ friedrichsUnitSphereSet U V :=
        ⟨u', hu'_mem, v', hv'_mem, hu'_norm, hv'_norm, rfl⟩
      have hle := le_csSup (bddAbove_friedrichsUnitSphereSet U V) hmem
      have hprod_le : ‖u‖ * ‖v‖ ≤ 1 := by nlinarith
      have hscale : ‖⟪u, v⟫_𝕜‖ = (‖u‖ * ‖v‖) * ‖⟪u', v'⟫_𝕜‖ := by
        simp only [u', v', inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul,
          RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hupos), abs_of_pos (inv_pos.mpr hvpos)]
        field_simp [hupos.ne', hvpos.ne']
      calc ‖⟪u, v⟫_𝕜‖ = (‖u‖ * ‖v‖) * ‖⟪u', v'⟫_𝕜‖ := hscale
        _ ≤ 1 * ‖⟪u', v'⟫_𝕜‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
        _ ≤ sSup (friedrichsUnitSphereSet U V) := by simpa using hle

/-- The Friedrichs cosine is nonnegative. -/
theorem friedrichsCosine_nonneg (U V : Submodule 𝕜 E) :
    0 ≤ U.friedrichsCosine V := by
  rw [friedrichsCosine_eq_sSup_unitBall]
  exact le_csSup (bddAbove_friedrichsUnitBallSet U V) (zero_mem_friedrichsUnitBallSet U V)

/-- The Friedrichs cosine is at most `1`. -/
theorem friedrichsCosine_le_one (U V : Submodule 𝕜 E) :
    U.friedrichsCosine V ≤ 1 := by
  rw [friedrichsCosine_eq_sSup_unitBall]
  refine csSup_le ⟨0, zero_mem_friedrichsUnitBallSet U V⟩ ?_
  rintro r ⟨u, -, v, -, hu, hv, rfl⟩
  exact (norm_inner_le_norm u v).trans (by nlinarith [norm_nonneg u, norm_nonneg v])

/-- The Friedrichs cosine is symmetric in `U` and `V`. -/
theorem friedrichsCosine_comm (U V : Submodule 𝕜 E) :
    U.friedrichsCosine V = V.friedrichsCosine U := by
  have hred : ∀ A B : Submodule 𝕜 E, B.reducedLeft A = B ⊓ (A ⊓ B)ᗮ := fun A B ↦ by
    rw [reducedLeft_def, inf_comm A B]
  rw [friedrichsCosine_eq_sSup_unitBall, friedrichsCosine_eq_sSup_unitBall]
  congr 1; ext r; constructor
  · rintro ⟨u, hu, v, hv, hnu, hnv, rfl⟩
    refine ⟨v, ?_, u, ?_, hnv, hnu, norm_inner_symm u v⟩
    · simpa [reducedLeft_def, inf_comm U V] using hv
    · simpa [reducedLeft_def, inf_comm U V] using hu
  · rintro ⟨v, hv, u, hu, hnv, hnu, rfl⟩
    refine ⟨u, ?_, v, ?_, hnu, hnv, norm_inner_symm v u⟩
    · simpa [hred] using hu
    · simpa [hred] using hv

/-- The Friedrichs cosine of any subspace with itself is `0`. -/
@[simp]
theorem friedrichsCosine_self (U : Submodule 𝕜 E) : U.friedrichsCosine U = 0 :=
  friedrichsCosine_of_reducedLeft_eq_bot_left (reducedLeft_self U)

/-- The Friedrichs cosine with `⊥` on the left is `0`. -/
@[simp]
theorem friedrichsCosine_bot_left (V : Submodule 𝕜 E) :
    (⊥ : Submodule 𝕜 E).friedrichsCosine V = 0 :=
  friedrichsCosine_of_reducedLeft_eq_bot_left (reducedLeft_bot_left V)

/-- The Friedrichs cosine with `⊥` on the right is `0`. -/
@[simp]
theorem friedrichsCosine_bot_right (U : Submodule 𝕜 E) :
    U.friedrichsCosine ⊥ = 0 :=
  friedrichsCosine_of_reducedLeft_eq_bot_right (reducedLeft_bot_left U)

/-- If `U ≤ V`, then `U.friedrichsCosine V = 0`. -/
theorem friedrichsCosine_of_le {U V : Submodule 𝕜 E} (h : U ≤ V) :
    U.friedrichsCosine V = 0 :=
  friedrichsCosine_of_reducedLeft_eq_bot_left (reducedLeft_of_le h)

/-- Orthogonal subspaces have Friedrichs cosine equal to `0`. -/
theorem friedrichsCosine_of_isOrtho {U V : Submodule 𝕜 E} (h : U ⟂ V) :
    U.friedrichsCosine V = 0 := by
  rw [friedrichsCosine_eq_sSup_unitBall]
  refine le_antisymm ?_ (le_csSup (bddAbove_friedrichsUnitBallSet U V)
    (zero_mem_friedrichsUnitBallSet U V))
  refine csSup_le ⟨0, zero_mem_friedrichsUnitBallSet U V⟩ ?_
  rintro r ⟨u, hu, v, hv, -, -, rfl⟩
  have hvu : ⟪v, u⟫_𝕜 = 0 := (V.mem_orthogonal u).mp (h hu.1) v hv.1
  rw [norm_inner_symm, hvu, norm_zero]

/-- Deduplicating exact overlap leaves the Friedrichs cosine unchanged. -/
@[simp]
theorem friedrichsCosine_reduced (U V : Submodule 𝕜 E) :
    (U.reducedLeft V).friedrichsCosine (V.reducedLeft U) = U.friedrichsCosine V := by
  have h1 : (U.reducedLeft V).reducedLeft (V.reducedLeft U) = U.reducedLeft V :=
    reducedLeft_reduced U V
  have h2 : (V.reducedLeft U).reducedLeft (U.reducedLeft V) = V.reducedLeft U :=
    reducedLeft_eq_self_of_disjoint
      (by rw [inf_comm]; exact reducedLeft_inf_reducedLeft_symm U V)
  rw [friedrichsCosine_eq_sSup_unitBall, friedrichsCosine_eq_sSup_unitBall, h1, h2]

/-- Bilinear inner-product bound controlled by `Submodule.friedrichsCosine` on the overlap-reduced
subspaces. -/
theorem norm_inner_le_friedrichsCosine_mul (U V : Submodule 𝕜 E) {u v : E}
    (hu : u ∈ U.reducedLeft V) (hv : v ∈ V.reducedLeft U) :
    ‖⟪u, v⟫_𝕜‖ ≤ U.friedrichsCosine V * ‖u‖ * ‖v‖ := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u' : E := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
  let v' : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu'_norm : ‖u'‖ ≤ 1 := by simp [u', norm_smul, inv_mul_cancel₀ hupos.ne']
  have hv'_norm : ‖v'‖ ≤ 1 := by simp [v', norm_smul, inv_mul_cancel₀ hvpos.ne']
  have hle : ‖⟪u', v'⟫_𝕜‖ ≤ U.friedrichsCosine V := by
    rw [friedrichsCosine_eq_sSup_unitBall]
    exact le_csSup (bddAbove_friedrichsUnitBallSet U V)
      ⟨u', Submodule.smul_mem _ _ hu, v', Submodule.smul_mem _ _ hv, hu'_norm, hv'_norm, rfl⟩
  have hscale : ‖⟪u', v'⟫_𝕜‖ * (‖u‖ * ‖v‖) = ‖⟪u, v⟫_𝕜‖ := by
    simp only [u', v', inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hupos), abs_of_pos (inv_pos.mpr hvpos)]
    field_simp [hupos.ne', hvpos.ne']
  calc ‖⟪u, v⟫_𝕜‖ = ‖⟪u', v'⟫_𝕜‖ * (‖u‖ * ‖v‖) := hscale.symm
    _ ≤ U.friedrichsCosine V * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg hupos.le hvpos.le)
    _ = U.friedrichsCosine V * ‖u‖ * ‖v‖ := (mul_assoc _ _ _).symm

private theorem map_orthogonal_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (S : Submodule 𝕜 E) :
    (S.map (e : E →ₗ[𝕜] F))ᗮ = Sᗮ.map (e : E →ₗ[𝕜] F) := by
  ext y
  simp only [mem_orthogonal, mem_map]
  constructor
  · intro hy
    refine ⟨e.symm y, fun x hx ↦ ?_, by simp⟩
    rw [← e.inner_map_map]
    simpa using hy (e x) ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    simpa using hx z hz

private theorem map_reducedLeft_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (U V : Submodule 𝕜 E) :
    (U.map (e : E →ₗ[𝕜] F)).reducedLeft (V.map (e : E →ₗ[𝕜] F)) =
      (U.reducedLeft V).map (e : E →ₗ[𝕜] F) := by
  rw [reducedLeft_def, reducedLeft_def, ← Submodule.map_inf (e : E →ₗ[𝕜] F) e.injective,
    map_orthogonal_linearIsometryEquiv, ← Submodule.map_inf (e : E →ₗ[𝕜] F) e.injective]

/-- `Submodule.friedrichsCosine` is invariant under linear isometric equivalences. -/
@[simp]
theorem friedrichsCosine_map_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (U V : Submodule 𝕜 E) :
    (U.map (e : E →ₗ[𝕜] F)).friedrichsCosine (V.map (e : E →ₗ[𝕜] F)) =
      U.friedrichsCosine V := by
  rw [friedrichsCosine_eq_sSup_unitBall, friedrichsCosine_eq_sSup_unitBall,
    map_reducedLeft_linearIsometryEquiv, map_reducedLeft_linearIsometryEquiv]
  congr 1; ext r; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hnu, hnv, rfl⟩
    have hnu' : ‖u‖ ≤ 1 := by simpa using hnu
    have hnv' : ‖v‖ ≤ 1 := by simpa using hnv
    exact ⟨u, hu, v, hv, hnu', hnv', by simp⟩
  · rintro ⟨u, hu, v, hv, hnu, hnv, rfl⟩
    refine ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, ?_, ?_, ?_⟩ <;> simp [hnu, hnv]

end FriedrichsDefinitions

/-! ### 3. Operator-Norm Characterization and Finite-Dimensional Properties -/

section ProjectionNormAndAngles

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- When both overlap-reduced subspaces admit orthogonal projections, the Friedrichs cosine equals
the operator norm $\|P_{U_0} P_{V_0}\|$ of the product of their orthogonal projections. -/
theorem friedrichsCosine_eq_norm_comp_starProjection (U V : Submodule 𝕜 E)
    [(U.reducedLeft V).HasOrthogonalProjection] [(V.reducedLeft U).HasOrthogonalProjection] :
    U.friedrichsCosine V =
      ‖(U.reducedLeft V).starProjection ∘L (V.reducedLeft U).starProjection‖ := by
  set U₀ := U.reducedLeft V
  set V₀ := V.reducedLeft U
  refine le_antisymm ?_ ?_
  · rw [friedrichsCosine_eq_sSup_unitBall]
    refine csSup_le ⟨0, zero_mem_friedrichsUnitBallSet U V⟩ ?_
    rintro r ⟨u, hu, v, hv, hnu, hnv, rfl⟩
    have hinner : ⟪u, v⟫_𝕜 = ⟪u, (U₀.starProjection ∘L V₀.starProjection) v⟫_𝕜 := by
      simp only [comp_apply, V₀.starProjection_eq_self_iff.mpr hv]
      rw [← U₀.inner_starProjection_left_eq_right, U₀.starProjection_eq_self_iff.mpr hu]
    rw [hinner]
    calc ‖⟪u, (U₀.starProjection ∘L V₀.starProjection) v⟫_𝕜‖
        ≤ ‖u‖ * ‖(U₀.starProjection ∘L V₀.starProjection) v‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖U₀.starProjection ∘L V₀.starProjection‖ * ‖v‖) :=
          mul_le_mul hnu ((U₀.starProjection ∘L V₀.starProjection).le_opNorm v)
            (norm_nonneg _) zero_le_one
      _ ≤ ‖U₀.starProjection ∘L V₀.starProjection‖ * 1 := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hnv (norm_nonneg _)
      _ = ‖U₀.starProjection ∘L V₀.starProjection‖ := mul_one _
  · refine opNorm_le_bound _ (friedrichsCosine_nonneg U V) fun x ↦ ?_
    set v := V₀.starProjection x
    set w := U₀.starProjection v
    change ‖w‖ ≤ U.friedrichsCosine V * ‖x‖
    have hv_mem : v ∈ V₀ := V₀.starProjection_apply_mem x
    have hw_mem : w ∈ U₀ := U₀.starProjection_apply_mem v
    have hv_norm : ‖v‖ ≤ ‖x‖ := V₀.norm_starProjection_apply_le x
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]
      exact mul_nonneg (friedrichsCosine_nonneg U V) (norm_nonneg x)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hww : ‖w‖ * ‖w‖ = ‖⟪w, v⟫_𝕜‖ := by
      have hsymm := U₀.inner_starProjection_left_eq_right v w
      rw [show U₀.starProjection v = w from rfl, U₀.starProjection_eq_self_iff.mpr hw_mem] at hsymm
      have hnorm : ‖⟪w, w⟫_𝕜‖ = ‖⟪v, w⟫_𝕜‖ := congrArg norm hsymm
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w),
        sq, norm_inner_symm] at hnorm
      exact hnorm
    have hbound : ‖w‖ * ‖w‖ ≤ U.friedrichsCosine V * ‖w‖ * ‖v‖ := by
      rw [hww]
      exact norm_inner_le_friedrichsCosine_mul U V hw_mem hv_mem
    have h1 : ‖w‖ ≤ U.friedrichsCosine V * ‖v‖ :=
      le_of_mul_le_mul_left (by linarith) hw_pos
    exact h1.trans (mul_le_mul_of_nonneg_left hv_norm (friedrichsCosine_nonneg U V))

/-- **Finite-dimensional strict Friedrichs bound**: in any finite-dimensional real or complex inner
product space, `U.friedrichsCosine V < 1`. -/
theorem friedrichsCosine_lt_one [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    U.friedrichsCosine V < 1 := by
  rw [friedrichsCosine_eq_norm_comp_starProjection]
  exact norm_comp_starProjection_lt_one (U.reducedLeft V) (V.reducedLeft U)
    (reducedLeft_inf_reducedLeft_symm U V)

/-- The cosine of `Submodule.friedrichsAngle` recovers `Submodule.friedrichsCosine`. -/
@[simp]
theorem cos_friedrichsAngle (U V : Submodule 𝕜 E) :
    Real.cos (U.friedrichsAngle V) = U.friedrichsCosine V :=
  Real.cos_arccos (by linarith [friedrichsCosine_nonneg U V]) (friedrichsCosine_le_one U V)

/-- The Friedrichs angle is nonnegative. -/
theorem friedrichsAngle_nonneg (U V : Submodule 𝕜 E) :
    0 ≤ U.friedrichsAngle V :=
  Real.arccos_nonneg _

/-- The Friedrichs angle is at most `π / 2`. -/
theorem friedrichsAngle_le_pi_div_two (U V : Submodule 𝕜 E) :
    U.friedrichsAngle V ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (friedrichsCosine_nonneg U V)

/-- In finite dimensions, the Friedrichs angle is strictly positive. -/
theorem friedrichsAngle_pos [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    0 < U.friedrichsAngle V :=
  Real.arccos_pos.mpr (friedrichsCosine_lt_one U V)

/-- The Friedrichs angle is symmetric in `U` and `V`. -/
theorem friedrichsAngle_comm (U V : Submodule 𝕜 E) :
    U.friedrichsAngle V = V.friedrichsAngle U := by
  rw [friedrichsAngle_def, friedrichsAngle_def, friedrichsCosine_comm]

/-- Orthogonal subspaces have Friedrichs angle `π / 2`. -/
theorem friedrichsAngle_of_isOrtho {U V : Submodule 𝕜 E} (h : U ⟂ V) :
    U.friedrichsAngle V = Real.pi / 2 := by
  rw [friedrichsAngle_def, friedrichsCosine_of_isOrtho h, Real.arccos_zero]

/-- The Friedrichs cross-coupling factor is symmetric in `U` and `V`. -/
theorem friedrichsCrossFactor_comm (U V : Submodule 𝕜 E) :
    U.friedrichsCrossFactor V = V.friedrichsCrossFactor U := by
  rw [friedrichsCrossFactor_def, friedrichsCrossFactor_def, friedrichsCosine_comm]

/-- Deduplicating exact overlap preserves `Submodule.friedrichsCrossFactor`. -/
@[simp]
theorem friedrichsCrossFactor_reduced (U V : Submodule 𝕜 E) :
    (U.reducedLeft V).friedrichsCrossFactor (V.reducedLeft U) = U.friedrichsCrossFactor V := by
  rw [friedrichsCrossFactor_def, friedrichsCrossFactor_def, friedrichsCosine_reduced]

/-- Orthogonal subspaces have Friedrichs cross-coupling factor equal to `1`. -/
theorem friedrichsCrossFactor_of_isOrtho {U V : Submodule 𝕜 E} (h : U ⟂ V) :
    U.friedrichsCrossFactor V = 1 := by
  rw [friedrichsCrossFactor_def, friedrichsCosine_of_isOrtho h]
  norm_num

/-- Any subspace has cross-coupling factor `1` with itself. -/
@[simp]
theorem friedrichsCrossFactor_self (U : Submodule 𝕜 E) :
    U.friedrichsCrossFactor U = 1 := by
  rw [friedrichsCrossFactor_def, friedrichsCosine_self]
  norm_num

/-- In finite dimensions, `1 ≤ U.friedrichsCrossFactor V`. -/
theorem one_le_friedrichsCrossFactor [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    1 ≤ U.friedrichsCrossFactor V := by
  rw [friedrichsCrossFactor_def, Real.le_sqrt (by norm_num) (by
    exact div_nonneg (by linarith [friedrichsCosine_nonneg U V])
      (sub_nonneg.mpr (friedrichsCosine_le_one U V)))]
  rw [one_pow, le_div_iff₀ (sub_pos.mpr (friedrichsCosine_lt_one U V))]
  linarith [friedrichsCosine_nonneg U V]

/-- In finite dimensions, `0 < U.friedrichsCrossFactor V`. -/
theorem friedrichsCrossFactor_pos [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    0 < U.friedrichsCrossFactor V :=
  zero_lt_one.trans_le (one_le_friedrichsCrossFactor U V)

/-- Squared cross-factor identity `(U.friedrichsCrossFactor V) ^ 2 = (1 + c_F) / (1 - c_F)`. -/
theorem friedrichsCrossFactor_sq (U V : Submodule 𝕜 E) :
    (U.friedrichsCrossFactor V) ^ 2 =
      (1 + U.friedrichsCosine V) / (1 - U.friedrichsCosine V) := by
  rw [friedrichsCrossFactor_def]
  exact Real.sq_sqrt (div_nonneg (by linarith [friedrichsCosine_nonneg U V])
    (sub_nonneg.mpr (friedrichsCosine_le_one U V)))

/-- Half-angle cotangent identity $\chi_\times(U, V) = \cot(\theta_F(U, V) / 2)$ in finite
dimensions. -/
theorem friedrichsCrossFactor_eq_cot_half [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    U.friedrichsCrossFactor V =
      Real.cos (U.friedrichsAngle V / 2) / Real.sin (U.friedrichsAngle V / 2) := by
  set θ := U.friedrichsAngle V
  have hθ_pos : 0 < θ := friedrichsAngle_pos U V
  have hθ_le : θ ≤ Real.pi / 2 := friedrichsAngle_le_pi_div_two U V
  have hhalf_pos : 0 < θ / 2 := half_pos hθ_pos
  have hhalf_lt_pi2 : θ / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt_pi2⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  have h2 : θ = 2 * (θ / 2) := by ring
  have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
  have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [h2, Real.cos_two_mul']
  have h1add : 1 + U.friedrichsCosine V = 2 * Real.cos (θ / 2) ^ 2 := by
    rw [← cos_friedrichsAngle U V]
    change 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2
    linarith
  have h1sub : 1 - U.friedrichsCosine V = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← cos_friedrichsAngle U V]
    change 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2
    linarith
  rw [friedrichsCrossFactor_def, h1add, h1sub,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), ← div_pow,
    Real.sqrt_sq (div_pos hcos_pos hsin_pos).le]

end ProjectionNormAndAngles

/-! ### 4. Rayleigh Bounds for Sum of Two Orthogonal Projectors -/

section ProjectorSumBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem re_inner_starProjection_self (S : Submodule 𝕜 E) [S.HasOrthogonalProjection]
    (w : E) : RCLike.re ⟪S.starProjection w, w⟫_𝕜 = ‖S.starProjection w‖ ^ 2 := by
  have h : ⟪S.starProjection w, w⟫_𝕜 = ⟪S.starProjection w, S.starProjection w⟫_𝕜 := by
    rw [← S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem w)]
  rw [h]
  exact @inner_self_eq_norm_sq 𝕜 E _ _ _ (S.starProjection w)

/-- Universal upper Rayleigh bound $\mathrm{Re}\langle (P_U + P_V) w, w \rangle \le 2 \|w\|^2$. -/
theorem re_inner_add_starProjection_le_two_mul_norm_sq (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (w : E) :
    RCLike.re ⟪(U.starProjection + V.starProjection) w, w⟫_𝕜 ≤ 2 * ‖w‖ ^ 2 := by
  rw [add_apply, inner_add_left, map_add, re_inner_starProjection_self,
    re_inner_starProjection_self]
  have hU : ‖U.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le w) 2
  have hV : ‖V.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le w) 2
  linarith

/-- Refined irredundant upper Rayleigh bound: when $U \cap V = \{0\}$,
$\mathrm{Re}\langle (P_U + P_V) w, w \rangle \le (1 + c_F(U, V)) \|w\|^2$ for every $w \in E$. -/
theorem re_inner_add_starProjection_le_one_add_friedrichsCosine_mul_norm_sq
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hdisj : U ⊓ V = ⊥) (w : E) :
    RCLike.re ⟪(U.starProjection + V.starProjection) w, w⟫_𝕜 ≤
      (1 + U.friedrichsCosine V) * ‖w‖ ^ 2 := by
  set x := U.starProjection w
  set y := V.starProjection w
  have hxU : x ∈ U.reducedLeft V := by
    rw [reducedLeft_eq_self_of_disjoint hdisj]; exact U.starProjection_apply_mem w
  have hyV : y ∈ V.reducedLeft U := by
    rw [reducedLeft_eq_self_of_disjoint (by rwa [inf_comm])]; exact V.starProjection_apply_mem w
  have hquad : RCLike.re ⟪(U.starProjection + V.starProjection) w, w⟫_𝕜 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [add_apply, inner_add_left, map_add, re_inner_starProjection_self,
      re_inner_starProjection_self]
  rw [hquad]
  set s := ‖x‖ ^ 2 + ‖y‖ ^ 2
  by_cases hs0 : s = 0
  · rw [hs0]
    exact mul_nonneg (by linarith [friedrichsCosine_nonneg U V]) (sq_nonneg _)
  have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
  have hre_xy : RCLike.re ⟪x, y⟫_𝕜 ≤ U.friedrichsCosine V * ‖x‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_friedrichsCosine_mul U V hxU hyV)
  have hxy_norm_sq : ‖x + y‖ ^ 2 ≤ (1 + U.friedrichsCosine V) * s := by
    rw [@norm_add_sq 𝕜]
    have hamgm : 2 * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have hc_nn : 0 ≤ U.friedrichsCosine V := friedrichsCosine_nonneg U V
    nlinarith
  have hcs : s ≤ ‖x + y‖ * ‖w‖ := by
    have hinner_eq : RCLike.re ⟪x + y, w⟫_𝕜 = s := by
      rw [inner_add_left, map_add, re_inner_starProjection_self, re_inner_starProjection_self]
    rw [← hinner_eq]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm (x + y) w)
  have hsq : s ^ 2 ≤ (1 + U.friedrichsCosine V) * s * ‖w‖ ^ 2 := by
    calc s ^ 2 ≤ (‖x + y‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ hs_pos.le hcs 2
      _ = ‖x + y‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ((1 + U.friedrichsCosine V) * s) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hxy_norm_sq (sq_nonneg _)
      _ = (1 + U.friedrichsCosine V) * s * ‖w‖ ^ 2 := rfl
  exact le_of_mul_le_mul_left (by linarith) hs_pos

private theorem sup_inf_reducedLeft_eq [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    (U ⊓ V) ⊔ U.reducedLeft V = U := by
  refine le_antisymm (sup_le inf_le_left (reducedLeft_le U V)) fun u hu ↦ ?_
  set M := U ⊓ V
  have hM : M.starProjection u ∈ M := M.starProjection_apply_mem u
  have hrem_orth : u - M.starProjection u ∈ Mᗮ := M.sub_starProjection_mem_orthogonal u
  have hrem_U : u - M.starProjection u ∈ U := U.sub_mem hu hM.1
  have hsum : u = M.starProjection u + (u - M.starProjection u) := by abel
  rw [hsum]
  exact Submodule.add_mem_sup hM ⟨hrem_U, hrem_orth⟩

/-- **Sharp lower Rayleigh bound on $U + V$**: in any finite-dimensional inner product space,
$(1 - c_F(U, V)) \|w\|^2 \le \mathrm{Re}\langle (P_U + P_V) w, w \rangle$ for every
$w \in U + V$. -/
theorem one_sub_friedrichsCosine_mul_norm_sq_le_re_inner_add_starProjection
    [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) {w : E} (hw : w ∈ U ⊔ V) :
    (1 - U.friedrichsCosine V) * ‖w‖ ^ 2 ≤
      RCLike.re ⟪(U.starProjection + V.starProjection) w, w⟫_𝕜 := by
  set M := U ⊓ V
  set U₀ := U.reducedLeft V
  set V₀ := V.reducedLeft U
  have hdecomp_UV : U ⊔ V = M ⊔ (U₀ ⊔ V₀) := by
    calc U ⊔ V = (M ⊔ U₀) ⊔ (M ⊔ V₀) := by
          rw [sup_inf_reducedLeft_eq U V,
            show M ⊔ V₀ = V by
              rw [show M = V ⊓ U from inf_comm U V]
              exact sup_inf_reducedLeft_eq V U]
      _ = M ⊔ (U₀ ⊔ V₀) := by ac_rfl
  have hw_mem' : w ∈ M ⊔ (U₀ ⊔ V₀) := hdecomp_UV ▸ hw
  obtain ⟨m₁, hm₁, s₀, hs₀, rfl⟩ := mem_sup.mp hw_mem'
  set xM := M.starProjection (m₁ + s₀)
  set w₀ := m₁ + s₀ - xM
  have hw₀_orth : w₀ ∈ Mᗮ := M.sub_starProjection_mem_orthogonal (m₁ + s₀)
  have hs₀_orth : s₀ ∈ Mᗮ := by
    have hle : U₀ ⊔ V₀ ≤ Mᗮ := sup_le (reducedLeft_le_orthogonal_inf U V) (by
      rw [show M = V ⊓ U from inf_comm U V]; exact reducedLeft_le_orthogonal_inf V U)
    exact hle hs₀
  have hxM_eq : xM = m₁ := by
    refine eq_starProjection_of_mem_orthogonal hm₁ ?_
    simpa [add_sub_cancel_left] using hs₀_orth
  have hw₀_eq : w₀ = s₀ := by simp [w₀, hxM_eq]
  have hw₀_mem : w₀ ∈ U₀ ⊔ V₀ := hw₀_eq ▸ hs₀
  obtain ⟨u₀, hu₀, v₀, hv₀, hw₀_sum⟩ := mem_sup.mp hw₀_mem
  have hPU : U.starProjection (m₁ + s₀) = m₁ + U₀.starProjection w₀ := by
    rw [map_add, U.starProjection_eq_self_iff.mpr hm₁.1, ← hw₀_eq]
    congr 1
    refine (eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · refine ⟨U.starProjection_apply_mem w₀, ?_⟩
      rw [SetLike.mem_coe, mem_orthogonal]
      intro z hz
      rw [← U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr hz.1]
      exact (mem_orthogonal M w₀).mp hw₀_orth z hz
    · rw [mem_orthogonal]
      intro z hz
      exact (mem_orthogonal U _).mp (U.sub_starProjection_mem_orthogonal w₀) z hz.1
  have hPV : V.starProjection (m₁ + s₀) = m₁ + V₀.starProjection w₀ := by
    rw [map_add, V.starProjection_eq_self_iff.mpr hm₁.2, ← hw₀_eq]
    congr 1
    refine (eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · refine ⟨V.starProjection_apply_mem w₀, ?_⟩
      rw [SetLike.mem_coe, mem_orthogonal]
      intro z hz
      have hzM : z ∈ M := ⟨hz.2, hz.1⟩
      rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hz.1]
      exact (mem_orthogonal M w₀).mp hw₀_orth z hzM
    · rw [mem_orthogonal]
      intro z hz
      exact (mem_orthogonal V _).mp (V.sub_starProjection_mem_orthogonal w₀) z hz.1
  have horth_m_w₀ : ⟪m₁, w₀⟫_𝕜 = 0 := (mem_orthogonal M w₀).mp hw₀_orth m₁ hm₁
  have hnorm_split : ‖m₁ + s₀‖ ^ 2 = ‖m₁‖ ^ 2 + ‖w₀‖ ^ 2 := by
    rw [← hw₀_eq, @norm_add_sq 𝕜, horth_m_w₀, map_zero, mul_zero, add_zero]
  have hquad_split : RCLike.re ⟪(U.starProjection + V.starProjection) (m₁ + s₀), m₁ + s₀⟫_𝕜 =
      2 * ‖m₁‖ ^ 2 + ‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2 := by
    have hreU : RCLike.re ⟪m₁ + U₀.starProjection w₀, m₁ + w₀⟫_𝕜 =
        ‖m₁‖ ^ 2 + ‖U₀.starProjection w₀‖ ^ 2 := by
      have hmU₀ : ⟪m₁, U₀.starProjection w₀⟫_𝕜 = 0 :=
        (M.mem_orthogonal _).mp (reducedLeft_le_orthogonal_inf U V
          (U₀.starProjection_apply_mem w₀)) m₁ hm₁
      have hU₀m : ⟪U₀.starProjection w₀, m₁⟫_𝕜 = 0 := inner_eq_zero_symm.mp hmU₀
      rw [inner_add_left, inner_add_right, inner_add_right, horth_m_w₀, hU₀m, add_zero, zero_add,
        map_add, @inner_self_eq_norm_sq 𝕜 E _ _ _ m₁, re_inner_starProjection_self]
    have hreV : RCLike.re ⟪m₁ + V₀.starProjection w₀, m₁ + w₀⟫_𝕜 =
        ‖m₁‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2 := by
      have hmV₀ : ⟪m₁, V₀.starProjection w₀⟫_𝕜 = 0 := by
        have hM' : m₁ ∈ V ⊓ U := ⟨hm₁.2, hm₁.1⟩
        exact ((V ⊓ U).mem_orthogonal _).mp (reducedLeft_le_orthogonal_inf V U
          (V₀.starProjection_apply_mem w₀)) m₁ hM'
      have hV₀m : ⟪V₀.starProjection w₀, m₁⟫_𝕜 = 0 := inner_eq_zero_symm.mp hmV₀
      rw [inner_add_left, inner_add_right, inner_add_right, horth_m_w₀, hV₀m, add_zero, zero_add,
        map_add, @inner_self_eq_norm_sq 𝕜 E _ _ _ m₁, re_inner_starProjection_self]
    rw [add_apply, inner_add_left, map_add, hPU, hPV, ← hw₀_eq, hreU, hreV]
    ring
  rw [hnorm_split, hquad_split]
  set c := U.friedrichsCosine V
  have hc_lt : c < 1 := friedrichsCosine_lt_one U V
  have hc_nn : 0 ≤ c := friedrichsCosine_nonneg U V
  have hm_bound : (1 - c) * ‖m₁‖ ^ 2 ≤ 2 * ‖m₁‖ ^ 2 := by nlinarith [sq_nonneg ‖m₁‖]
  have hw₀_bound :
      (1 - c) * ‖w₀‖ ^ 2 ≤ ‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2 := by
    by_cases hw₀_zero : w₀ = 0
    · simp [hw₀_zero]
    have hw₀_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀_zero)
    have hinner_uv : -RCLike.re ⟪u₀, v₀⟫_𝕜 ≤ c * ‖u₀‖ * ‖v₀‖ := by
      have habs : |RCLike.re ⟪u₀, v₀⟫_𝕜| ≤ c * ‖u₀‖ * ‖v₀‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_friedrichsCosine_mul U V hu₀ hv₀)
      linarith [neg_le_abs (RCLike.re ⟪u₀, v₀⟫_𝕜)]
    have hw₀_lower : (1 - c) * (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) ≤ ‖w₀‖ ^ 2 := by
      rw [← hw₀_sum, @norm_add_sq 𝕜]
      have hamgm : 2 * (‖u₀‖ * ‖v₀‖) ≤ ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 := by nlinarith [sq_nonneg (‖u₀‖ - ‖v₀‖)]
      nlinarith
    have hw₀_cs : ‖w₀‖ ^ 2 ≤
        ‖U₀.starProjection w₀‖ * ‖u₀‖ + ‖V₀.starProjection w₀‖ * ‖v₀‖ := by
      have h1 : ‖w₀‖ ^ 2 = RCLike.re ⟪w₀, u₀⟫_𝕜 + RCLike.re ⟪w₀, v₀⟫_𝕜 := by
        calc ‖w₀‖ ^ 2 = RCLike.re ⟪w₀, w₀⟫_𝕜 := (@inner_self_eq_norm_sq 𝕜 E _ _ _ w₀).symm
          _ = RCLike.re ⟪w₀, u₀ + v₀⟫_𝕜 := by rw [hw₀_sum]
          _ = RCLike.re ⟪w₀, u₀⟫_𝕜 + RCLike.re ⟪w₀, v₀⟫_𝕜 := by rw [inner_add_right, map_add]
      have hu_p : RCLike.re ⟪w₀, u₀⟫_𝕜 ≤ ‖U₀.starProjection w₀‖ * ‖u₀‖ := by
        have heq : ⟪w₀, u₀⟫_𝕜 = ⟪U₀.starProjection w₀, u₀⟫_𝕜 := by
          rw [U₀.inner_starProjection_left_eq_right, U₀.starProjection_eq_self_iff.mpr hu₀]
        rw [heq]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hv_p : RCLike.re ⟪w₀, v₀⟫_𝕜 ≤ ‖V₀.starProjection w₀‖ * ‖v₀‖ := by
        have heq : ⟪w₀, v₀⟫_𝕜 = ⟪V₀.starProjection w₀, v₀⟫_𝕜 := by
          rw [V₀.inner_starProjection_left_eq_right, V₀.starProjection_eq_self_iff.mpr hv₀]
        rw [heq]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      linarith
    have hcs_sq : (‖U₀.starProjection w₀‖ * ‖u₀‖ + ‖V₀.starProjection w₀‖ * ‖v₀‖) ^ 2 ≤
        (‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) * (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
      nlinarith [sq_nonneg (‖U₀.starProjection w₀‖ * ‖v₀‖ - ‖V₀.starProjection w₀‖ * ‖u₀‖)]
    have hw₀_pow4 : (1 - c) * (‖w₀‖ ^ 2) ^ 2 ≤
        (‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) * ‖w₀‖ ^ 2 := by
      have h1 : (‖w₀‖ ^ 2) ^ 2 ≤
          (‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) * (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) :=
        (pow_le_pow_left₀ hw₀_pos.le hw₀_cs 2).trans hcs_sq
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hc_lt).le
      have h3 : (1 - c) * ((‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) *
          (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2)) ≤
          (‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) * ‖w₀‖ ^ 2 := by
        calc (1 - c) * ((‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) *
              (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2))
            = (‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) *
                ((1 - c) * (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2)) := by ring
          _ ≤ (‖U₀.starProjection w₀‖ ^ 2 + ‖V₀.starProjection w₀‖ ^ 2) * ‖w₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hw₀_lower (by positivity)
      exact h2.trans h3
    exact le_of_mul_le_mul_right (by linarith) hw₀_pos
  linarith

end ProjectorSumBounds

/-! ### 5. Two-Dimensional Planar Line Witnesses -/

section PlanarWitnesses

/-- The horizontal axis $\mathbb{R} e_0 \subseteq \mathbb{R}^2$. -/
def planarHorizontalLine : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ WithLp.toLp 2 ![1, 0]

/-- The tilted line $\mathbb{R} (\cos \theta\, e_0 + \sin \theta\, e_1) \subseteq \mathbb{R}^2$. -/
def planarTiltedLine (θ : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private theorem norm_planarHorizontalGen :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp

private theorem norm_planarTiltedGen (θ : ℝ) :
    ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

private theorem inner_planarGenerators (θ : ℝ) :
    ⟪(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = Real.cos θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- For every $\theta \in (0, \pi / 2]$, the horizontal axis and the $\theta$-tilted line in
$\mathbb{R}^2$ have trivial intersection and Friedrichs cosine equal to $\cos \theta$. -/
theorem friedrichsCosine_planarHorizontal_planarTilted {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi / 2) :
    planarHorizontalLine.friedrichsCosine (planarTiltedLine θ) = Real.cos θ := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set vθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hdisj : planarHorizontalLine ⊓ planarTiltedLine θ = ⊥ := by
    ext x
    simp only [mem_inf, planarHorizontalLine, planarTiltedLine, mem_span_singleton, mem_bot]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    have h1 : (a • e₀) 1 = (b • vθ) 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (ha.trans hb.symm)
    have h1' : 0 = b * Real.sin θ := by simpa [e₀, vθ] using h1
    have hb0 : b = 0 := (mul_eq_zero.mp h1'.symm).resolve_right hsin_pos.ne'
    rw [← hb, hb0, zero_smul]
  have hredL : planarHorizontalLine.reducedLeft (planarTiltedLine θ) = planarHorizontalLine :=
    reducedLeft_eq_self_of_disjoint hdisj
  have hredR : (planarTiltedLine θ).reducedLeft planarHorizontalLine = planarTiltedLine θ :=
    reducedLeft_eq_self_of_disjoint (by rwa [inf_comm])
  rw [friedrichsCosine_eq_sSup_unitBall]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_friedrichsUnitBallSet _ _⟩ ?_
    rintro r ⟨u, hu, v, hv, hnu, hnv, rfl⟩
    rw [hredL, planarHorizontalLine, mem_span_singleton] at hu
    rw [hredR, planarTiltedLine, mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    have ha_le : |a| ≤ 1 := by
      have h := hnu; rwa [norm_smul, norm_planarHorizontalGen, mul_one, Real.norm_eq_abs] at h
    have hb_le : |b| ≤ 1 := by
      have h := hnv; rwa [norm_smul, norm_planarTiltedGen θ, mul_one, Real.norm_eq_abs] at h
    rw [real_inner_smul_left, real_inner_smul_right, inner_planarGenerators θ, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg hcos_nn]
    have hab : |a| * (|b| * Real.cos θ) ≤ 1 * (1 * Real.cos θ) :=
      mul_le_mul ha_le (mul_le_mul_of_nonneg_right hb_le hcos_nn) (by positivity) zero_le_one
    linarith
  · refine le_csSup (bddAbove_friedrichsUnitBallSet _ _) ?_
    refine ⟨e₀, ?_, vθ, ?_, norm_planarHorizontalGen.le, (norm_planarTiltedGen θ).le, ?_⟩
    · rw [hredL]; exact subset_span (Set.mem_singleton e₀)
    · rw [hredR]; exact subset_span (Set.mem_singleton vθ)
    · rw [inner_planarGenerators θ, Real.norm_eq_abs, abs_of_nonneg hcos_nn]

/-- For every $\theta \in (0, \pi / 2]$, the planar lines at angle $\theta$ realize
$\chi_\times = \cos(\theta / 2) / \sin(\theta / 2)$. -/
theorem friedrichsCrossFactor_planarHorizontal_planarTilted {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi / 2) :
    planarHorizontalLine.friedrichsCrossFactor (planarTiltedLine θ) =
      Real.cos (θ / 2) / Real.sin (θ / 2) := by
  rw [friedrichsCrossFactor_eq_cot_half, friedrichsAngle_def,
    friedrichsCosine_planarHorizontal_planarTilted hθ₀ hθ₁,
    Real.arccos_cos hθ₀.le (by linarith [Real.pi_pos])]

end PlanarWitnesses

end Submodule
