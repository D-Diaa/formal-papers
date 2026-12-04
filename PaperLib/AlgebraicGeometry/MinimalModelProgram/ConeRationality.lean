module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction

/-!
# Mori Cone Decompositions, Kawamata Rationality, and Bend-and-Break Bounds

Mori's cone theorem describes the local polyhedral structure of the Kleiman–Mori cone of curves
$\overline{\mathrm{NE}}(X)$ inside the canonical-negative half-space: although
$\overline{\mathrm{NE}}(X)$ may possess infinitely many extremal rays accumulating toward the
hyperplane $(K_X + \Delta)^\perp$ and curved cross-sections inside $(K_X + \Delta) \ge 0$, every
shifted half-space $(K_X + \Delta + \varepsilon H) \le 0$ for an ample (or cone-nonnegative,
ray-positive) functional $\varphi_H$ and $\varepsilon > 0$ contains only finitely many extremal
rays, each spanned by a rational curve of bounded anticanonical degree produced by Mori's
bend-and-break deformation method.

From this shifted local finiteness and bounded-degree integrality follows Kawamata's rationality and
bounded-denominator theorem: whenever $\varphi_K$ takes a negative value on a pointed convex cone
$C$, the nef scaling threshold $\lambda^* = \inf \{ t \ge 0 \mid \varphi_K + t \varphi_H \ge 0
\text{ on } C \}$ is attained on one of finitely many extremal rays, exposes an extremal face of
$C$, and has reciprocal rationality threshold $\tau^* = (\lambda^*)^{-1} = p / q$ with unique
coprime positive integers $p, q \ge 1$ satisfying $q \le u v B$.

## Main declarations

- `PointedCone.nonnegSubcone`, `PointedCone.IsMoriConeDecomp`, `PointedCone.shiftRaySet`,
  `PointedCone.IsShiftFiniteRayFamily`: half-space nonnegative subcones $C_{\varphi \ge 0}$, Mori
  cone decompositions $C = C_{\varphi_K \ge 0} \sqcup \mathrm{cone}\{r_i \mid i \in I\}$, shifted
  sublevel index sets $I_\varepsilon(\varphi_K, \varphi_H, r)$, and shifted ray finiteness.
- `PointedCone.IsMoriConeDecomp.eq_nonnegSubcone_sup_shift`,
  `PointedCone.IsMoriConeDecomp.exists_neg_iff_nonempty`,
  `PointedCone.IsMoriConeDecomp.exists_extremal_nef_threshold`,
  `TauCeti.exists_extremal_nef_threshold_moriCone`: shifted finite cone decomposition, non-nef
  nonemptiness characterization, extremal attainment of the nef scaling threshold $\lambda^*$, and
  specialization to `TauCeti.moriCone` and `TauCeti.nefCone`.
- `PointedCone.IsMoriConeDecomp.existsUnique_coprime_kawamata_threshold`,
  `TauCeti.existsUnique_coprime_kawamata_threshold_moriCone`: Kawamata's rationality and
  bounded-denominator theorem ($\tau^* = p / q$, $\lambda^* = q / p$, $\gcd(p, q) = 1$,
  $q \le u v B$) in abstract pointed cones and on `TauCeti.moriCone` / `TauCeti.nefCone`.
- `AlgebraicGeometry.bendAndBreakDim`, `AlgebraicGeometry.bendAndBreakDim_zero_one`,
  `AlgebraicGeometry.bendAndBreakDim_zero_two`,
  `AlgebraicGeometry.bendAndBreakDim_zero_two_le_one_iff`,
  `AlgebraicGeometry.lt_iff_two_le_bendAndBreakDim_zero_two`,
  `AlgebraicGeometry.exists_pow_bendAndBreakDim_ge_one`: Mori's pointed bend-and-break expected
  dimension $M(n, g, b, d) = d + (1 - g - b) n$, smooth extremal curve length bound $d \le n + 1$,
  and Frobenius degree amplification.
- `PointedCone.planarShiftedQuarterCone`, `PointedCone.planarAmpleFunctional`,
  `PointedCone.planarSumFunctional`, `PointedCone.isMoriConeDecomp_planarShiftedQuarterCone`,
  `PointedCone.isShiftFiniteRayFamily_planarShiftedQuarterCone`,
  `PointedCone.not_isShiftFiniteRayFamily_planarShiftedQuarterCone_sum`,
  `PointedCone.isShiftFiniteRayFamily_accumulatingNat`: explicit `[Nontrivial]` planar and
  countable accumulating positive and negative witnesses on `Fin 2 → ℝ`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### Part 1: Half-Space Subcones, Mori Cone Decompositions, and Shifted Ray Finiteness -/

namespace PointedCone

section OrderedSemiringNonneg
variable {R M : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid M] [Module R M]

/-- The $\varphi$-nonnegative subcone $C_{\varphi \ge 0} = \{z \in C \mid 0 \le \varphi(z)\}$ of a
pointed cone $C$ cut out by a linear functional $\varphi \in M^*$. -/
def nonnegSubcone (C : PointedCone R M) (φ : Module.Dual R M) : PointedCone R M where
  carrier := { z : M | z ∈ C ∧ 0 ≤ φ z }
  zero_mem' := by simp
  add_mem' {u v} hu hv := ⟨C.add_mem hu.1 hv.1, by rw [map_add]; exact add_nonneg hu.2 hv.2⟩
  smul_mem' c {z} hz := ⟨C.smul_mem c.2 hz.1, by
    rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]; exact mul_nonneg c.2 hz.2⟩

/-- Definitional carrier identity for `PointedCone.nonnegSubcone`. -/
theorem nonnegSubcone_def (C : PointedCone R M) (φ : Module.Dual R M) :
    (C.nonnegSubcone φ : Set M) = { z : M | z ∈ C ∧ 0 ≤ φ z } := rfl

/-- Membership characterization for `PointedCone.nonnegSubcone`. -/
@[simp, grind =]
theorem mem_nonnegSubcone_iff {C : PointedCone R M} {φ : Module.Dual R M} {z : M} :
    z ∈ C.nonnegSubcone φ ↔ z ∈ C ∧ 0 ≤ φ z := Iff.rfl

/-- The $\varphi$-nonnegative subcone of $C$ is contained in $C$. -/
theorem nonnegSubcone_le (C : PointedCone R M) (φ : Module.Dual R M) :
    C.nonnegSubcone φ ≤ C := fun _ hz ↦ hz.1

/-- The $\varphi$-nonnegative subcone of $C$ equals $C$ if and only if $\varphi$ is nonnegative on
every element of $C$. -/
theorem nonnegSubcone_eq_self_iff {C : PointedCone R M} {φ : Module.Dual R M} :
    C.nonnegSubcone φ = C ↔ ∀ z ∈ C, 0 ≤ φ z := by
  refine ⟨fun h z hz ↦ (mem_nonnegSubcone_iff.mp (h ▸ hz)).2, fun h ↦ ?_⟩
  ext z; exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, h z hz⟩⟩

/-- Monotonicity of `PointedCone.nonnegSubcone` with respect to cone inclusion. -/
theorem nonnegSubcone_mono {C₁ C₂ : PointedCone R M} (h : C₁ ≤ C₂) (φ : Module.Dual R M) :
    C₁.nonnegSubcone φ ≤ C₂.nonnegSubcone φ := fun _ hz ↦ ⟨h hz.1, hz.2⟩

/-- For the zero functional, the nonnegative subcone of $C$ equals $C$. -/
@[simp]
theorem nonnegSubcone_zero (C : PointedCone R M) :
    C.nonnegSubcone (0 : Module.Dual R M) = C := by
  rw [nonnegSubcone_eq_self_iff]; intro z _; simp

/-- The kernel intersection $C \sqcap \ker \varphi$ lies inside the nonnegative subcone
$C_{\varphi \ge 0}$. -/
theorem inf_ker_le_nonnegSubcone (C : PointedCone R M) (φ : Module.Dual R M) :
    C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) ≤ C.nonnegSubcone φ :=
  fun _ hz ↦ ⟨hz.1, (LinearMap.mem_ker.mp hz.2).ge⟩

end OrderedSemiringNonneg

section MoriConeDecomp
variable {R M I : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- A pointed cone $C \subseteq M$ over a linearly ordered commutative ring $R$ admits a **Mori cone
decomposition** with respect to $(\varphi_K, (r_i)_{i \in I})$ when each $r_i$ generates an extremal
ray of $C$ with $\varphi_K(r_i) < 0$ and $C = C_{\varphi_K \ge 0} \sqcup \mathrm{cone}\{r_i \mid
i \in I\}$. -/
def IsMoriConeDecomp (C : PointedCone R M) (φK : Module.Dual R M) (r : I → M) : Prop :=
  (∀ i : I, C.IsExtremalRayGen (r i) ∧ φK (r i) < 0) ∧
    C = C.nonnegSubcone φK ⊔ PointedCone.hull R (Set.range r)

/-- Definitional unfolding of `PointedCone.IsMoriConeDecomp`. -/
theorem isMoriConeDecomp_def (C : PointedCone R M) (φK : Module.Dual R M) (r : I → M) :
    C.IsMoriConeDecomp φK r = ((∀ i : I, C.IsExtremalRayGen (r i) ∧ φK (r i) < 0) ∧
      C = C.nonnegSubcone φK ⊔ PointedCone.hull R (Set.range r)) := rfl

/-- Conjunctive characterization of `PointedCone.IsMoriConeDecomp`. -/
@[grind =]
theorem isMoriConeDecomp_iff {C : PointedCone R M} {φK : Module.Dual R M} {r : I → M} :
    C.IsMoriConeDecomp φK r ↔
      (∀ i : I, C.IsExtremalRayGen (r i) ∧ φK (r i) < 0) ∧
        C = C.nonnegSubcone φK ⊔ PointedCone.hull R (Set.range r) := Iff.rfl

/-- Each indexed vector $r_i$ in a Mori cone decomposition generates an extremal ray of $C$. -/
theorem IsMoriConeDecomp.isExtremalRayGen {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) (i : I) : C.IsExtremalRayGen (r i) :=
  (h.1 i).1

/-- Each conic ray $R \cdot_+ r_i$ in a Mori cone decomposition is an extremal ray of $C$. -/
theorem IsMoriConeDecomp.isExtremalRay {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) (i : I) : C.IsExtremalRay (R ∙₊ r i) :=
  (h.isExtremalRayGen i).isExtremalRay

/-- Each extremal ray generator $r_i$ in a Mori cone decomposition pairs strictly negatively with
$\varphi_K$. -/
theorem IsMoriConeDecomp.apply_lt_zero {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) (i : I) : φK (r i) < 0 :=
  (h.1 i).2

/-- Decomposition identity $C = C_{\varphi_K \ge 0} \sqcup \mathrm{cone}(\mathrm{range}\, r)$ of a
Mori cone decomposition. -/
theorem IsMoriConeDecomp.eq_nonnegSubcone_sup {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) :
    C = C.nonnegSubcone φK ⊔ PointedCone.hull R (Set.range r) :=
  h.2

/-- Every indexed extremal ray generator $r_i$ in a Mori cone decomposition belongs to $C$. -/
theorem IsMoriConeDecomp.ray_mem {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) (i : I) : r i ∈ C :=
  (h.isExtremalRayGen i).mem

/-- Every indexed extremal ray generator $r_i$ in a Mori cone decomposition is nonzero. -/
theorem IsMoriConeDecomp.ray_ne_zero {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) (i : I) : r i ≠ 0 :=
  (h.isExtremalRayGen i).ne_zero

/-- Over an empty index type $I$, $C$ admits a Mori cone decomposition with respect to $\varphi_K$
if and only if $\varphi_K$ is nonnegative on all of $C$. -/
theorem isMoriConeDecomp_isEmpty_iff [IsEmpty I] {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} : C.IsMoriConeDecomp φK r ↔ ∀ z ∈ C, 0 ≤ φK z := by
  have hrange : Set.range r = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ IsEmpty.false i
  rw [isMoriConeDecomp_iff, hrange]
  simp only [IsEmpty.forall_iff, true_and, Submodule.span_empty, sup_bot_eq]
  exact ⟨fun h ↦ nonnegSubcone_eq_self_iff.mp h.symm,
    fun h ↦ (nonnegSubcone_eq_self_iff.mpr h).symm⟩

/-- **Non-nef characterization in a Mori cone decomposition.** Given a Mori cone decomposition of
$C$ with respect to $(\varphi_K, (r_i)_{i \in I})$, there exists $z \in C$ with $\varphi_K(z) < 0$
if and only if the index set $I$ is nonempty. -/
theorem IsMoriConeDecomp.exists_neg_iff_nonempty {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) :
    (∃ z ∈ C, φK z < 0) ↔ Nonempty I := by
  refine ⟨fun ⟨z, hzC, hzneg⟩ ↦ ?_, fun ⟨i⟩ ↦ ⟨r i, h.ray_mem i, h.apply_lt_zero i⟩⟩
  by_contra hEmpty
  have hrange : Set.range r = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ hEmpty ⟨i⟩
  have hC : C = C.nonnegSubcone φK := by simpa [hrange] using h.eq_nonnegSubcone_sup
  exact not_lt_of_ge (mem_nonnegSubcone_iff.mp (hC ▸ hzC)).2 hzneg

/-- Dual form of `IsMoriConeDecomp.exists_neg_iff_nonempty`: $\varphi_K$ is nonnegative on all of
$C$ if and only if the extremal ray index type $I$ is empty. -/
theorem IsMoriConeDecomp.forall_nonneg_iff_isEmpty {C : PointedCone R M} {φK : Module.Dual R M}
    {r : I → M} (h : C.IsMoriConeDecomp φK r) :
    (∀ z ∈ C, 0 ≤ φK z) ↔ IsEmpty I := by
  rw [← not_nonempty_iff, ← h.exists_neg_iff_nonempty]; push Not; rfl

end MoriConeDecomp

section ShiftFiniteReal
variable {M I : Type*} [AddCommGroup M] [Module ℝ M]

/-- Shifted sublevel index set $I_\varepsilon(\varphi_K, \varphi_H, r) = \{i \in I \mid
\varphi_K(r_i) + \varepsilon \varphi_H(r_i) \le 0\}$ of rays remaining nonpositive after perturbing
$\varphi_K$ by $\varepsilon \varphi_H$. -/
def shiftRaySet (φK φH : Module.Dual ℝ M) (r : I → M) (ε : ℝ) : Set I :=
  { i : I | φK (r i) + ε * φH (r i) ≤ 0 }

/-- Definitional unfolding of `PointedCone.shiftRaySet`. -/
theorem shiftRaySet_def (φK φH : Module.Dual ℝ M) (r : I → M) (ε : ℝ) :
    shiftRaySet φK φH r ε = { i : I | φK (r i) + ε * φH (r i) ≤ 0 } := rfl

/-- Membership characterization for `PointedCone.shiftRaySet`. -/
@[simp, grind =]
theorem mem_shiftRaySet_iff {φK φH : Module.Dual ℝ M} {r : I → M} {ε : ℝ} {i : I} :
    i ∈ shiftRaySet φK φH r ε ↔ φK (r i) + ε * φH (r i) ≤ 0 := Iff.rfl

/-- When $\varphi_H(r_i) \ge 0$ for every $i \in I$, the sublevel set `shiftRaySet φK φH r ε` is
antitone in $\varepsilon$. -/
theorem shiftRaySet_antitone {φK φH : Module.Dual ℝ M} {r : I → M}
    (hH : ∀ i : I, 0 ≤ φH (r i)) : Antitone (shiftRaySet φK φH r) := by
  intro ε₁ ε₂ hε i hi
  rw [mem_shiftRaySet_iff] at hi ⊢
  have hmul : ε₁ * φH (r i) ≤ ε₂ * φH (r i) := mul_le_mul_of_nonneg_right hε (hH i)
  linarith

/-- A ray family $(r_i)_{i \in I}$ in a real vector space $M$ is **shift-finite** with respect to
$(\varphi_K, \varphi_H)$ when $\varphi_H(r_i) > 0$ for every $i \in I$ and the sublevel set
`shiftRaySet φK φH r ε` is finite for every $\varepsilon > 0$. -/
def IsShiftFiniteRayFamily (φK φH : Module.Dual ℝ M) (r : I → M) : Prop :=
  (∀ i : I, 0 < φH (r i)) ∧ ∀ ε : ℝ, 0 < ε → (shiftRaySet φK φH r ε).Finite

/-- Definitional unfolding of `PointedCone.IsShiftFiniteRayFamily`. -/
theorem isShiftFiniteRayFamily_def (φK φH : Module.Dual ℝ M) (r : I → M) :
    IsShiftFiniteRayFamily φK φH r =
      ((∀ i : I, 0 < φH (r i)) ∧ ∀ ε : ℝ, 0 < ε → (shiftRaySet φK φH r ε).Finite) := rfl

/-- Conjunctive characterization of `PointedCone.IsShiftFiniteRayFamily`. -/
@[grind =]
theorem isShiftFiniteRayFamily_iff {φK φH : Module.Dual ℝ M} {r : I → M} :
    IsShiftFiniteRayFamily φK φH r ↔
      (∀ i : I, 0 < φH (r i)) ∧ ∀ ε : ℝ, 0 < ε → (shiftRaySet φK φH r ε).Finite := Iff.rfl

/-- Positivity $\varphi_H(r_i) > 0$ on every ray generator in a shift-finite family. -/
theorem IsShiftFiniteRayFamily.apply_pos {φK φH : Module.Dual ℝ M} {r : I → M}
    (h : IsShiftFiniteRayFamily φK φH r) (i : I) : 0 < φH (r i) := h.1 i

/-- Finiteness of `shiftRaySet φK φH r ε` for every $\varepsilon > 0$ under shift-finiteness. -/
theorem IsShiftFiniteRayFamily.finite_shiftRaySet {φK φH : Module.Dual ℝ M} {r : I → M}
    (h : IsShiftFiniteRayFamily φK φH r) {ε : ℝ} (hε : 0 < ε) :
    (shiftRaySet φK φH r ε).Finite := h.2 ε hε

/-- Antitonicity of `shiftRaySet` in $\varepsilon$ for any shift-finite ray family. -/
theorem IsShiftFiniteRayFamily.antitone_shiftRaySet {φK φH : Module.Dual ℝ M} {r : I → M}
    (h : IsShiftFiniteRayFamily φK φH r) : Antitone (shiftRaySet φK φH r) :=
  shiftRaySet_antitone fun i ↦ (h.apply_pos i).le

/-- Over a finite index type `I`, any ray family on which $\varphi_H$ is strictly positive is
automatically shift-finite. -/
theorem IsShiftFiniteRayFamily.of_finite [Finite I] {φK φH : Module.Dual ℝ M} {r : I → M}
    (hH : ∀ i : I, 0 < φH (r i)) : IsShiftFiniteRayFamily φK φH r :=
  ⟨hH, fun _ _ ↦ Set.toFinite _⟩

/-! ### Part 2: Shifted Finite Generation and Extremal Attainment of the Nef Threshold -/

/-- **Shifted Mori cone decomposition.** If $C$ admits a Mori cone decomposition with respect to
$(\varphi_K, (r_i)_{i \in I})$ and $\varphi_H \ge 0$ on $C$, then for every $\varepsilon > 0$ one
has $C = C_{\varphi_K + \varepsilon \varphi_H \ge 0} \sqcup \mathrm{cone}\{r_i \mid i \in
I_\varepsilon(\varphi_K, \varphi_H, r)\}$. -/
theorem IsMoriConeDecomp.eq_nonnegSubcone_sup_shift {C : PointedCone ℝ M}
    {φK φH : Module.Dual ℝ M} {r : I → M}
    (hMori : C.IsMoriConeDecomp φK r) (hH : ∀ z ∈ C, 0 ≤ φH z) {ε : ℝ} (hε : 0 < ε) :
    C = C.nonnegSubcone (φK + ε • φH) ⊔
      PointedCone.hull ℝ (r '' shiftRaySet φK φH r ε) := by
  refine le_antisymm ?_ (sup_le (nonnegSubcone_le C _) ?_)
  · conv_lhs => rw [hMori.eq_nonnegSubcone_sup]
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro z hz
      refine Submodule.mem_sup_left ⟨hz.1, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_nonneg hz.2 (mul_nonneg hε.le (hH z hz.1))
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ shiftRaySet φK φH r ε
      · exact Submodule.mem_sup_right (subset_hull ⟨i, hi, rfl⟩)
      · rw [mem_shiftRaySet_iff, not_le] at hi
        refine Submodule.mem_sup_left ⟨hMori.ray_mem i, ?_⟩
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        exact hi.le
  · exact Submodule.span_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact hMori.ray_mem i)

/-- **Explicit `Finset` form of shifted finite generation.** Under a Mori cone decomposition and
shift-finiteness with $\varphi_H \ge 0$ on $C$, every $\varepsilon > 0$ admits a `Finset` $J
\subseteq I$ of indices in $I_\varepsilon$ such that $C = C_{\varphi_K + \varepsilon \varphi_H \ge
0} \sqcup \mathrm{cone}(r(J))$. -/
theorem IsMoriConeDecomp.exists_finset_eq_nonnegSubcone_sup_shift {C : PointedCone ℝ M}
    {φK φH : Module.Dual ℝ M} {r : I → M}
    (hMori : C.IsMoriConeDecomp φK r) (hShift : IsShiftFiniteRayFamily φK φH r)
    (hH : ∀ z ∈ C, 0 ≤ φH z) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset I,
      (J : Set I) = shiftRaySet φK φH r ε ∧
        C = C.nonnegSubcone (φK + ε • φH) ⊔ PointedCone.hull ℝ (r '' (J : Set I)) := by
  have hfin := hShift.finite_shiftRaySet hε
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  exact hMori.eq_nonnegSubcone_sup_shift hH hε

/-- **Extremal attainment of the nef scaling threshold.** Suppose $C \subseteq M$ admits a Mori cone
decomposition with respect to $(\varphi_K, (r_i)_{i \in I})$, $(r_i)_{i \in I}$ is shift-finite
with respect to $(\varphi_K, \varphi_H)$, $\varphi_H$ is nonnegative on $C$, and there exists
$z \in C$ with $\varphi_K(z) < 0$. Then there exists an extremal ray index $i^* \in I$ such that,
setting $\lambda^* = -\varphi_K(r_{i^*}) / \varphi_H(r_{i^*})$, one has $\lambda^* > 0$,
$-\varphi_K(r_i) / \varphi_H(r_i) \le \lambda^*$ for all $i \in I$, $\varphi_K + t \varphi_H \ge 0$
on $C \iff \lambda^* \le t$, $\lambda^* = \inf \{ t \ge 0 \mid \forall z \in C,\; 0 \le (\varphi_K
+ t \varphi_H)(z) \}$, and $\varphi_K + \lambda^* \varphi_H$ supports $C$ along a face containing
$\mathbb{R} \cdot_+ r_{i^*}$. -/
theorem IsMoriConeDecomp.exists_extremal_nef_threshold {C : PointedCone ℝ M}
    {φK φH : Module.Dual ℝ M} {r : I → M}
    (hMori : C.IsMoriConeDecomp φK r) (hShift : IsShiftFiniteRayFamily φK φH r)
    (hH : ∀ z ∈ C, 0 ≤ φH z) (hNeg : ∃ z ∈ C, φK z < 0) :
    ∃ iStar : I,
      let «λStar» : ℝ := -φK (r iStar) / φH (r iStar)
      0 < «λStar» ∧
        (∀ i : I, -φK (r i) / φH (r i) ≤ «λStar») ∧
        (∀ t : ℝ, (∀ z ∈ C, 0 ≤ (φK + t • φH) z) ↔ «λStar» ≤ t) ∧
        «λStar» = sInf { t : ℝ | 0 ≤ t ∧ ∀ z ∈ C, 0 ≤ (φK + t • φH) z } ∧
        (φK + «λStar» • φH) (r iStar) = 0 ∧
        (∀ z ∈ C, 0 ≤ (φK + «λStar» • φH) z) ∧
        C.IsSupportingFunctional (φK + «λStar» • φH)
          (C ⊓ PointedCone.ofSubmodule (LinearMap.ker (φK + «λStar» • φH))) ∧
        (ℝ ∙₊ r iStar) ≤ C ⊓ PointedCone.ofSubmodule (LinearMap.ker (φK + «λStar» • φH)) := by
  obtain ⟨i₀⟩ : Nonempty I := hMori.exists_neg_iff_nonempty.mp hNeg
  let ε₀ : ℝ := -φK (r i₀) / (2 * φH (r i₀))
  have hHi₀ : 0 < φH (r i₀) := hShift.apply_pos i₀
  have hKi₀ : φK (r i₀) < 0 := hMori.apply_lt_zero i₀
  have hε₀_pos : 0 < ε₀ := div_pos (neg_pos.mpr hKi₀) (mul_pos zero_lt_two hHi₀)
  have hi₀_mem : i₀ ∈ shiftRaySet φK φH r ε₀ := by
    rw [mem_shiftRaySet_iff]
    have heq : φK (r i₀) + ε₀ * φH (r i₀) = φK (r i₀) / 2 := by
      dsimp [ε₀]; field_simp [hHi₀.ne']; ring
    linarith
  have hfin : (shiftRaySet φK φH r ε₀).Finite := hShift.finite_shiftRaySet hε₀_pos
  let S : Finset I := hfin.toFinset
  have hSne : S.Nonempty := ⟨i₀, hfin.mem_toFinset.mpr hi₀_mem⟩
  let ratio : I → ℝ := fun i ↦ -φK (r i) / φH (r i)
  obtain ⟨iStar, _, hiStarMax⟩ := S.exists_max_image ratio hSne
  refine ⟨iStar, ?_⟩
  intro lStar
  have hHiStar : 0 < φH (r iStar) := hShift.apply_pos iStar
  have hKiStar : φK (r iStar) < 0 := hMori.apply_lt_zero iStar
  have hl_pos : 0 < lStar := div_pos (neg_pos.mpr hKiStar) hHiStar
  have hε₀_lt : ε₀ < lStar := by
    have hle : ratio i₀ ≤ lStar := hiStarMax i₀ (hfin.mem_toFinset.mpr hi₀_mem)
    have h2 : 2 * ε₀ = ratio i₀ := by dsimp [ε₀, ratio]; field_simp [hHi₀.ne']
    linarith
  have hall_le : ∀ i : I, -φK (r i) / φH (r i) ≤ lStar := fun i ↦ by
    by_cases hi : i ∈ shiftRaySet φK φH r ε₀
    · exact hiStarMax i (hfin.mem_toFinset.mpr hi)
    · rw [mem_shiftRaySet_iff, not_le] at hi
      have hlt_ε₀ : -φK (r i) / φH (r i) < ε₀ := by
        rw [div_lt_iff₀ (hShift.apply_pos i)]; linarith
      exact (hlt_ε₀.trans hε₀_lt).le
  have hiff_nef : ∀ t : ℝ, (∀ z ∈ C, 0 ≤ (φK + t • φH) z) ↔ lStar ≤ t := fun t ↦ by
    refine ⟨fun hnonneg ↦ ?_, fun hle z hz ↦ ?_⟩
    · have hri := hnonneg (r iStar) (hMori.ray_mem iStar)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hri
      dsimp [lStar]; rw [div_le_iff₀ hHiStar]; linarith
    · have ht_pos : 0 < t := hl_pos.trans_le hle
      have hz' : z ∈ C.nonnegSubcone φK ⊔ PointedCone.hull ℝ (Set.range r) :=
        hMori.eq_nonnegSubcone_sup ▸ hz
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_nonneg hu hv)
        (fun c _ _ hw ↦ by rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]; exact mul_nonneg c.2 hw)
        (show z ∈ Submodule.span (Nonneg ℝ) ((C.nonnegSubcone φK : Set M) ∪ Set.range r) by
          rwa [Submodule.span_union, Submodule.span_eq])
      rintro w (hw | ⟨i, rfl⟩)
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        exact add_nonneg hw.2 (mul_nonneg ht_pos.le (hH w hw.1))
      · have hi_le := (div_le_iff₀ (hShift.apply_pos i)).mp ((hall_le i).trans hle)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
  have hsInf : lStar = sInf { t : ℝ | 0 ≤ t ∧ ∀ z ∈ C, 0 ≤ (φK + t • φH) z } := by
    symm
    exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨lStar, hl_pos.le, (hiff_nef lStar).mpr le_rfl⟩
      (fun t ht ↦ (hiff_nef t).mp ht.2)
      fun _ hw ↦ ⟨lStar, ⟨hl_pos.le, (hiff_nef lStar).mpr le_rfl⟩, hw⟩
  have hzero : (φK + lStar • φH) (r iStar) = 0 :=
    (add_smul_apply_eq_zero_iff_eq_neg_div hHiStar.ne' lStar).mpr rfl
  have hnonneg_l : ∀ z ∈ C, 0 ≤ (φK + lStar • φH) z := (hiff_nef lStar).mpr le_rfl
  exact ⟨hl_pos, hall_le, hiff_nef, hsInf, hzero, hnonneg_l,
    isSupportingFunctional_iff.mpr ⟨hnonneg_l, rfl⟩,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨hMori.ray_mem iStar, LinearMap.mem_ker.mpr hzero⟩)⟩

/-! ### Part 3: Kawamata's Rationality and Bounded-Denominator Theorem -/

private lemma existsUnique_coprime_pos_nat_of_div {N D B : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hDB : D ≤ B) :
    ∃! pq : ℕ × ℕ,
      1 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
        ((N : ℝ) / (D : ℝ)) = (pq.1 : ℝ) / (pq.2 : ℝ) ∧
        ((D : ℝ) / (N : ℝ)) = (pq.2 : ℝ) / (pq.1 : ℝ) ∧ pq.2 ≤ B := by
  let g := Nat.gcd N D
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left D hN
  let p := N / g
  let q := D / g
  have hp_pos : 1 ≤ p := Nat.div_pos (Nat.gcd_le_left D hN) hg_pos
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.gcd_le_right N hD) hg_pos
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hNp : N = p * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left N D)).symm
  have hDq : D = q * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right N D)).symm
  have hqB : q ≤ B := (Nat.div_le_self D g).trans hDB
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp_pos)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq_pos)
  have hdiv : (N : ℝ) / (D : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [hNp, hDq]; push_cast; field_simp [hgR, hqR]
  have hdiv_inv : (D : ℝ) / (N : ℝ) = (q : ℝ) / (p : ℝ) := by
    rw [hNp, hDq]; push_cast; field_simp [hgR, hpR]
  refine ⟨(p, q), ⟨hp_pos, hq_pos, hcop, hdiv, hdiv_inv, hqB⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨_, hq', hcop', hdiv', _, _⟩
  have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq')
  have hmulR : (p : ℝ) * (q' : ℝ) = (p' : ℝ) * (q : ℝ) :=
    (div_eq_div_iff hqR hq'R).mp (hdiv.symm.trans hdiv')
  have hmulN : p * q' = p' * q := by exact_mod_cast hmulR
  have hpp' : p' = p := Nat.dvd_antisymm
    (hcop'.dvd_of_dvd_mul_right ⟨q, hmulN⟩) (hcop.dvd_of_dvd_mul_right ⟨q', hmulN.symm⟩)
  subst hpp'
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp_pos hmulN)

/-- **Reciprocal nef-threshold equivalence.** Suppose $\lambda^* > 0$, $\varphi_H \ge 0$ on $C$, and
for every $s \in \mathbb{R}$, $\varphi_K + s \varphi_H \ge 0$ on $C$ iff $\lambda^* \le s$. Then for
every $t \ge 0$, $\varphi_H + t \varphi_K \ge 0$ on $C$ if and only if $t \le (\lambda^*)^{-1}$. -/
theorem forall_nonneg_add_smul_iff_le_inv {C : PointedCone ℝ M} {φK φH : Module.Dual ℝ M}
    {«λStar» : ℝ} (hpos : 0 < «λStar») (hH : ∀ z ∈ C, 0 ≤ φH z)
    (hiff : ∀ s : ℝ, (∀ z ∈ C, 0 ≤ (φK + s • φH) z) ↔ «λStar» ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    (∀ z ∈ C, 0 ≤ (φH + t • φK) z) ↔ t ≤ «λStar»⁻¹ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_smul, add_zero, inv_nonneg.mpr hpos.le, iff_true]; exact hH
  · have hscale : (∀ z ∈ C, 0 ≤ (φH + t • φK) z) ↔ ∀ z ∈ C, 0 ≤ (φK + t⁻¹ • φH) z := by
      refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
      · have hz0 := h z hz
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hz0 ⊢
        have hmul := mul_nonneg (inv_nonneg.mpr ht_pos.le) hz0
        have heq : t⁻¹ * (φH z + t * φK z) = φK z + t⁻¹ * φH z := by field_simp [ht_pos.ne']; ring
        rwa [heq] at hmul
      · have hz0 := h z hz
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hz0 ⊢
        have hmul := mul_nonneg ht_pos.le hz0
        have heq : t * (φK z + t⁻¹ * φH z) = φH z + t * φK z := by field_simp [ht_pos.ne']; ring
        rwa [heq] at hmul
    rw [hscale, hiff, le_inv_comm₀ hpos ht_pos]

/-- **Kawamata's rationality and bounded-denominator theorem.** Under a Mori cone decomposition and
shift-finiteness with $\varphi_H \ge 0$ on $C$ and $\exists z \in C,\; \varphi_K(z) < 0$, assume
positive integers $u, v \ge 1$ and $B \in \mathbb{N}$ satisfy for every $i \in I$:
1. $u\, \varphi_K(r_i) = -b$ for some integer $1 \le b \le u B$ (automatically forcing $B \ge 1$),
2. $v\, \varphi_H(r_i) = a$ for some integer $a \ge 1$.

Then there exists an extremal ray index $i^* \in I$ such that, setting
$\lambda^* = -\varphi_K(r_{i^*}) / \varphi_H(r_{i^*}) > 0$ and $\tau^* = (\lambda^*)^{-1} > 0$,
$\lambda^*$ is the nef scaling threshold, $\tau^*$ is the reciprocal rationality threshold
($\varphi_H + t \varphi_K \ge 0$ on $C$ for $t \ge 0 \iff t \le \tau^*$), and there exist unique
coprime positive integers $p, q \ge 1$ with $\tau^* = p / q$, $\lambda^* = q / p$, and
$q \le u v B$. -/
theorem IsMoriConeDecomp.existsUnique_coprime_kawamata_threshold {C : PointedCone ℝ M}
    {φK φH : Module.Dual ℝ M} {r : I → M}
    (hMori : C.IsMoriConeDecomp φK r) (hShift : IsShiftFiniteRayFamily φK φH r)
    (hH : ∀ z ∈ C, 0 ≤ φH z) (hNeg : ∃ z ∈ C, φK z < 0) {u v B : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hIntK : ∀ i : I, ∃ b : ℕ, 1 ≤ b ∧ b ≤ u * B ∧ (u : ℝ) * φK (r i) = -(b : ℝ))
    (hIntH : ∀ i : I, ∃ a : ℕ, 1 ≤ a ∧ (v : ℝ) * φH (r i) = (a : ℝ)) :
    ∃ iStar : I,
      let «λStar» : ℝ := -φK (r iStar) / φH (r iStar)
      let «τStar» : ℝ := «λStar»⁻¹
      0 < «λStar» ∧ 0 < «τStar» ∧
        (∀ s : ℝ, (∀ z ∈ C, 0 ≤ (φK + s • φH) z) ↔ «λStar» ≤ s) ∧
        (∀ t : ℝ, 0 ≤ t → ((∀ z ∈ C, 0 ≤ (φH + t • φK) z) ↔ t ≤ «τStar»)) ∧
        ∃! pq : ℕ × ℕ,
          1 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
            «τStar» = (pq.1 : ℝ) / (pq.2 : ℝ) ∧
            «λStar» = (pq.2 : ℝ) / (pq.1 : ℝ) ∧
            pq.2 ≤ u * v * B := by
  obtain ⟨iStar, hl_pos, _, hiff_nef, _, _, _, _, _⟩ :=
    hMori.exists_extremal_nef_threshold hShift hH hNeg
  refine ⟨iStar, ?_⟩
  intro lStar tStar
  have ht_pos : 0 < tStar := inv_pos.mpr hl_pos
  have hiff_rec : ∀ t : ℝ, 0 ≤ t → ((∀ z ∈ C, 0 ≤ (φH + t • φK) z) ↔ t ≤ tStar) :=
    fun t ht ↦ forall_nonneg_add_smul_iff_le_inv hl_pos hH hiff_nef ht
  obtain ⟨b, hb1, hbuB, hbEq⟩ := hIntK iStar
  obtain ⟨a, ha1, haEq⟩ := hIntH iStar
  have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu)
  have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hv)
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb1)
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha1)
  have hK_eq : -φK (r iStar) = (b : ℝ) / (u : ℝ) := by rw [eq_div_iff huR]; linarith
  have hH_eq : φH (r iStar) = (a : ℝ) / (v : ℝ) := by rw [eq_div_iff hvR]; linarith
  have hl_frac : lStar = ((v * b : ℕ) : ℝ) / ((u * a : ℕ) : ℝ) := by
    change -φK (r iStar) / φH (r iStar) = _; rw [hK_eq, hH_eq]; push_cast
    field_simp [huR, hvR, hbR, haR]
  have ht_frac : tStar = ((u * a : ℕ) : ℝ) / ((v * b : ℕ) : ℝ) := by
    change lStar⁻¹ = _; rw [hl_frac, inv_div]
  have hvb_le : v * b ≤ u * v * B :=
    (Nat.mul_le_mul_left v hbuB).trans_eq (by ring)
  obtain ⟨pq, hpq, hpq_uniq⟩ :=
    existsUnique_coprime_pos_nat_of_div (Nat.mul_pos hu ha1) (Nat.mul_pos hv hb1) hvb_le
  refine ⟨hl_pos, ht_pos, hiff_nef, hiff_rec, pq, ?_, ?_⟩
  · exact ⟨hpq.1, hpq.2.1, hpq.2.2.1, ht_frac.trans hpq.2.2.2.1, hl_frac.trans hpq.2.2.2.2.1,
      hpq.2.2.2.2.2⟩
  · rintro pq' ⟨hp', hq', hcop', ht', hl', hle'⟩
    exact hpq_uniq pq' ⟨hp', hq', hcop', ht_frac.symm.trans ht', hl_frac.symm.trans hl', hle'⟩

end ShiftFiniteReal

end PointedCone

/-! ### Part 4: Kleiman–Mori Specialization to `TauCeti.moriCone` and `TauCeti.nefCone` -/

namespace TauCeti

section MoriNefSpecialization
variable {L N I : Type*} [AddCommGroup L] [AddCommGroup N]
  (b : L →ₗ[ℤ] N →ₗ[ℤ] ℤ) (S : Set N)

/-- Membership of a divisor pencil $K + t \cdot H$ in `TauCeti.nefCone b S` is equivalent to
nonnegativity of the base-changed numerical functional $\varphi_K + t \varphi_H$ across
`TauCeti.moriCone b S`. -/
theorem mem_nefCone_add_smul_iff (K H : ℝ ⊗[ℤ] LeftNumericalQuotient b) (t : ℝ) :
    K + t • H ∈ nefCone b S ↔
      ∀ z ∈ moriCone b S,
        0 ≤ ((numericalPairing b).baseChangePairing ℝ K +
          t • (numericalPairing b).baseChangePairing ℝ H) z := by
  rw [nefCone_eq_dual_moriCone, PointedCone.mem_dual]
  exact ⟨fun h z hz ↦ by simpa [LinearMap.flip_apply, map_add, map_smul] using h hz,
    fun h z hz ↦ by simpa [LinearMap.flip_apply, map_add, map_smul] using h z hz⟩

private lemma exists_neg_moriCone_of_not_mem_nefCone
    {K : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hK_not_nef : K ∉ nefCone b S) :
    ∃ z ∈ moriCone b S, (numericalPairing b).baseChangePairing ℝ K z < 0 := by
  by_contra hAll
  push Not at hAll
  apply hK_not_nef
  have h0 : K + (0 : ℝ) • K ∈ nefCone b S := by
    rw [mem_nefCone_add_smul_iff]
    intro z hz
    simpa using hAll z hz
  simpa using h0

/-- **Kleiman–Mori nef-threshold attainment on `TauCeti.moriCone` and `TauCeti.nefCone`.** Given a
nef class $H \in \mathrm{nefCone}(b, S)$, a non-nef class $K \notin \mathrm{nefCone}(b, S)$, and a
shift-finite Mori cone decomposition of `TauCeti.moriCone b S` with respect to $\varphi_K =
b_{\mathbb{R}}(K, -)$ and $\varphi_H = b_{\mathbb{R}}(H, -)$, the nef threshold $\lambda^* =
\inf \{ t \ge 0 \mid K + t H \in \mathrm{nefCone}(b, S) \}$ is strictly positive, attained on an
extremal ray $r_{i^*}$, satisfies $K + t H \in \mathrm{nefCone}(b, S) \iff \lambda^* \le t$, and
exposes an extremal supporting face of `TauCeti.moriCone b S` containing $\mathbb{R} \cdot_+
r_{i^*}$. -/
theorem exists_extremal_nef_threshold_moriCone
    {K H : ℝ ⊗[ℤ] LeftNumericalQuotient b} {r : I → ℝ ⊗[ℤ] RightNumericalQuotient b}
    (hH : H ∈ nefCone b S) (hK_not_nef : K ∉ nefCone b S)
    (hMori : (moriCone b S).IsMoriConeDecomp ((numericalPairing b).baseChangePairing ℝ K) r)
    (hShift : PointedCone.IsShiftFiniteRayFamily ((numericalPairing b).baseChangePairing ℝ K)
      ((numericalPairing b).baseChangePairing ℝ H) r) :
    let φK := (numericalPairing b).baseChangePairing ℝ K
    let φH := (numericalPairing b).baseChangePairing ℝ H
    ∃ iStar : I,
      let «λStar» : ℝ := -φK (r iStar) / φH (r iStar)
      0 < «λStar» ∧
        (∀ i : I, -φK (r i) / φH (r i) ≤ «λStar») ∧
        (∀ t : ℝ, K + t • H ∈ nefCone b S ↔ «λStar» ≤ t) ∧
        «λStar» = sInf { t : ℝ | 0 ≤ t ∧ K + t • H ∈ nefCone b S } ∧
        K + «λStar» • H ∈ nefCone b S ∧
        (φK + «λStar» • φH) (r iStar) = 0 ∧
        (moriCone b S).IsSupportingFunctional (φK + «λStar» • φH)
          (moriCone b S ⊓ PointedCone.ofSubmodule (LinearMap.ker (φK + «λStar» • φH))) ∧
        (ℝ ∙₊ r iStar) ≤
          moriCone b S ⊓ PointedCone.ofSubmodule (LinearMap.ker (φK + «λStar» • φH)) := by
  intro φK φH
  have hH_nonneg : ∀ z ∈ moriCone b S, 0 ≤ φH z :=
    (PointedCone.isSupportingFunctional_moriCone_of_mem_nefCone b S hH).1
  obtain ⟨iStar, hl_pos, hall_le, hiff, hsInf, hzero, _, hsup, hray_le⟩ :=
    hMori.exists_extremal_nef_threshold hShift hH_nonneg
      (exists_neg_moriCone_of_not_mem_nefCone b S hK_not_nef)
  refine ⟨iStar, ?_⟩
  intro lStar
  have hiff_nef : ∀ t : ℝ, K + t • H ∈ nefCone b S ↔ lStar ≤ t := fun t ↦
    (mem_nefCone_add_smul_iff b S K H t).trans (hiff t)
  have hset_eq : { t : ℝ | 0 ≤ t ∧ K + t • H ∈ nefCone b S } =
      { t : ℝ | 0 ≤ t ∧ ∀ z ∈ moriCone b S, 0 ≤ (φK + t • φH) z } := by
    ext t; simp only [Set.mem_ofPred_eq, mem_nefCone_add_smul_iff]; rfl
  exact ⟨hl_pos, hall_le, hiff_nef, hset_eq ▸ hsInf, (hiff_nef lStar).mpr le_rfl, hzero, hsup,
    hray_le⟩

/-- **Kawamata's rationality theorem on `TauCeti.moriCone` and `TauCeti.nefCone`.** Under the
hypotheses of `TauCeti.exists_extremal_nef_threshold_moriCone` together with Cartier-index and
degree bounds $1 \le -u \varphi_K(r_i) \le u B$ ($u \ge 1$) and $1 \le v \varphi_H(r_i)$ ($v \ge
1$), both the nef threshold $\lambda^*$ and reciprocal threshold $\tau^* = (\lambda^*)^{-1}$ are
rational with unique coprime positive numerator and denominator $p, q \ge 1$ satisfying $\tau^* =
p / q$, $\lambda^* = q / p$, and $q \le u v B$. -/
theorem existsUnique_coprime_kawamata_threshold_moriCone
    {K H : ℝ ⊗[ℤ] LeftNumericalQuotient b} {r : I → ℝ ⊗[ℤ] RightNumericalQuotient b}
    (hH : H ∈ nefCone b S) (hK_not_nef : K ∉ nefCone b S)
    (hMori : (moriCone b S).IsMoriConeDecomp ((numericalPairing b).baseChangePairing ℝ K) r)
    (hShift : PointedCone.IsShiftFiniteRayFamily ((numericalPairing b).baseChangePairing ℝ K)
      ((numericalPairing b).baseChangePairing ℝ H) r)
    {u v B : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hIntK : ∀ i : I, ∃ d : ℕ, 1 ≤ d ∧ d ≤ u * B ∧
      (u : ℝ) * (numericalPairing b).baseChangePairing ℝ K (r i) = -(d : ℝ))
    (hIntH : ∀ i : I, ∃ a : ℕ, 1 ≤ a ∧
      (v : ℝ) * (numericalPairing b).baseChangePairing ℝ H (r i) = (a : ℝ)) :
    let φK := (numericalPairing b).baseChangePairing ℝ K
    let φH := (numericalPairing b).baseChangePairing ℝ H
    ∃ iStar : I,
      let «λStar» : ℝ := -φK (r iStar) / φH (r iStar)
      let «τStar» : ℝ := «λStar»⁻¹
      0 < «λStar» ∧ 0 < «τStar» ∧
        (∀ s : ℝ, K + s • H ∈ nefCone b S ↔ «λStar» ≤ s) ∧
        (∀ t : ℝ, 0 ≤ t → (H + t • K ∈ nefCone b S ↔ t ≤ «τStar»)) ∧
        ∃! pq : ℕ × ℕ,
          1 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
            «τStar» = (pq.1 : ℝ) / (pq.2 : ℝ) ∧
            «λStar» = (pq.2 : ℝ) / (pq.1 : ℝ) ∧
            pq.2 ≤ u * v * B := by
  intro φK φH
  have hH_nonneg : ∀ z ∈ moriCone b S, 0 ≤ φH z :=
    (PointedCone.isSupportingFunctional_moriCone_of_mem_nefCone b S hH).1
  obtain ⟨iStar, hl_pos, ht_pos, hiff_s, hiff_t, hpq⟩ :=
    hMori.existsUnique_coprime_kawamata_threshold hShift hH_nonneg
      (exists_neg_moriCone_of_not_mem_nefCone b S hK_not_nef) hu hv hIntK hIntH
  exact ⟨iStar, hl_pos, ht_pos, fun s ↦ (mem_nefCone_add_smul_iff b S K H s).trans (hiff_s s),
    fun t ht ↦ (mem_nefCone_add_smul_iff b S H K t).trans (hiff_t t ht), hpq⟩

end MoriNefSpecialization

end TauCeti

/-! ### Part 5: Mori's Bend-and-Break Dimension Deficit and Degree Amplification -/

namespace AlgebraicGeometry

/-- Mori's pointed bend-and-break expected deformation dimension
$M(n, g, b, d) = d + (1 - g - b) n \in \mathbb{Z}$ for maps from a smooth projective curve of genus
$g$ to a smooth variety of dimension $n$ fixing $b$ basepoints with anticanonical degree $d =
-K_X \cdot f_* C$. -/
def bendAndBreakDim (n g b : ℕ) (d : ℤ) : ℤ :=
  d + (1 - (g : ℤ) - (b : ℤ)) * (n : ℤ)

/-- Definitional unfolding of `AlgebraicGeometry.bendAndBreakDim`. -/
theorem bendAndBreakDim_def (n g b : ℕ) (d : ℤ) :
    bendAndBreakDim n g b d = d + (1 - (g : ℤ) - (b : ℤ)) * (n : ℤ) := rfl

/-- One-pointed rational curve specialization $M(n, 0, 1, d) = d$. -/
@[simp, grind =]
theorem bendAndBreakDim_zero_one (n : ℕ) (d : ℤ) :
    bendAndBreakDim n 0 1 d = d := by simp [bendAndBreakDim]

/-- Two-pointed rational curve specialization $M(n, 0, 2, d) = d - n$. -/
@[simp, grind =]
theorem bendAndBreakDim_zero_two (n : ℕ) (d : ℤ) :
    bendAndBreakDim n 0 2 d = d - (n : ℤ) := by rw [bendAndBreakDim]; ring

/-- One-pointed arbitrary-genus specialization $M(n, g, 1, d) = d - g n$. -/
theorem bendAndBreakDim_one_basepoint (n g : ℕ) (d : ℤ) :
    bendAndBreakDim n g 1 d = d - (g : ℤ) * (n : ℤ) := by rw [bendAndBreakDim]; ring

/-- **Mori's smooth extremal rational curve length bound.** Because $\dim \mathrm{Aut}(\mathbb{P}^1;
0, \infty) = 1$, non-splitting of two-pointed rational curve deformations ($M(n, 0, 2, d) \le 1$) is
equivalent to the anticanonical degree bound $d \le n + 1$. -/
theorem bendAndBreakDim_zero_two_le_one_iff (n : ℕ) (d : ℤ) :
    bendAndBreakDim n 0 2 d ≤ 1 ↔ d ≤ (n : ℤ) + 1 := by rw [bendAndBreakDim_zero_two]; omega

/-- **Contrapositive bend-and-break criterion.** A rational curve has anticanonical degree
$d > n + 1$ if and only if its two-pointed deformation dimension satisfies $M(n, 0, 2, d) \ge 2$. -/
theorem lt_iff_two_le_bendAndBreakDim_zero_two (n : ℕ) (d : ℤ) :
    (n : ℤ) + 1 < d ↔ 2 ≤ bendAndBreakDim n 0 2 d := by rw [bendAndBreakDim_zero_two]; omega

/-- Increasing the number of incidence basepoints decreases `bendAndBreakDim` antitonically. -/
theorem bendAndBreakDim_anti_basepoints {n g b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (d : ℤ) :
    bendAndBreakDim n g b₂ d ≤ bendAndBreakDim n g b₁ d := by
  rw [bendAndBreakDim, bendAndBreakDim]; nlinarith

/-- Increasing the source curve genus decreases `bendAndBreakDim` antitonically. -/
theorem bendAndBreakDim_anti_genus {n g₁ g₂ b : ℕ} (hg : g₁ ≤ g₂) (d : ℤ) :
    bendAndBreakDim n g₂ b d ≤ bendAndBreakDim n g₁ b d := by
  rw [bendAndBreakDim, bendAndBreakDim]; nlinarith

/-- **Frobenius degree amplification for bend-and-break.** For every integer $p \ge 2$, dimension
$n \ge 0$, genus $g \ge 0$, and positive anticanonical degree $d \ge 1$, there exists a Frobenius
iteration $k \in \mathbb{N}$ such that both $M(n, g, 1, p^k d) \ge 1$ and
$M(n, g, 0, p^k d) \ge 1$. -/
theorem exists_pow_bendAndBreakDim_ge_one {p : ℕ} (hp : 2 ≤ p) (n g : ℕ) {d : ℤ} (hd : 1 ≤ d) :
    ∃ k : ℕ, 1 ≤ bendAndBreakDim n g 1 ((p : ℤ) ^ k * d) ∧
      1 ≤ bendAndBreakDim n g 0 ((p : ℤ) ^ k * d) := by
  have hpow : g * n + 1 ≤ p ^ (g * n) := Nat.succ_le_of_lt (Nat.lt_pow_self (by omega))
  have hpowZ : (g : ℤ) * (n : ℤ) + 1 ≤ (p : ℤ) ^ (g * n) := by exact_mod_cast hpow
  have hmul : (p : ℤ) ^ (g * n) ≤ (p : ℤ) ^ (g * n) * d :=
    le_mul_of_one_le_right (pow_nonneg (by omega) _) hd
  have h1 : 1 ≤ bendAndBreakDim n g 1 ((p : ℤ) ^ (g * n) * d) := by
    rw [bendAndBreakDim_one_basepoint]; linarith
  exact ⟨g * n, h1, h1.trans (bendAndBreakDim_anti_basepoints (Nat.zero_le 1) _)⟩

end AlgebraicGeometry

/-! ### Part 6: Concrete `[Nontrivial]` Planar and Countable Cone Witnesses on `Fin 2 → ℝ` -/

namespace PointedCone

/-- Explicit closed shifted quarter-plane cone
$C = \{z \in \mathbb{R}^2 \mid 0 \le z_0 \land 0 \le z_0 + z_1\}$ in `Fin 2 → ℝ`, generated by
$r_0 = (1, -1)$ and $w_0 = (0, 1)$. -/
def planarShiftedQuarterCone : PointedCone ℝ (Fin 2 → ℝ) where
  carrier := { z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 0 + z 1 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact ⟨add_nonneg ha.1 hb.1, by linarith [ha.2, hb.2]⟩
  smul_mem' c {z} hz := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] at hz ⊢
    exact ⟨mul_nonneg c.2 hz.1, by nlinarith [c.2, hz.2]⟩

/-- Definitional carrier identity for `PointedCone.planarShiftedQuarterCone`. -/
theorem planarShiftedQuarterCone_def :
    (planarShiftedQuarterCone : Set (Fin 2 → ℝ)) =
      { z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 0 + z 1 } := rfl

/-- Membership characterization for `PointedCone.planarShiftedQuarterCone`. -/
@[simp, grind =]
theorem mem_planarShiftedQuarterCone_iff {z : Fin 2 → ℝ} :
    z ∈ planarShiftedQuarterCone ↔ 0 ≤ z 0 ∧ 0 ≤ z 0 + z 1 := Iff.rfl

/-- Boundary supporting functional $\tilde{\varphi}_H(z) = z_0 + z_1$ on `Fin 2 → ℝ`, which is
nonnegative on `planarShiftedQuarterCone` but vanishes along the extremal ray generator
$r_0 = (1, -1)$. -/
def planarSumFunctional : Module.Dual ℝ (Fin 2 → ℝ) where
  toFun z := z 0 + z 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- Definitional evaluation formula for `PointedCone.planarSumFunctional`. -/
@[simp, grind =]
theorem planarSumFunctional_apply (z : Fin 2 → ℝ) : planarSumFunctional z = z 0 + z 1 := rfl

/-- Strictly cone-positive ample functional $\varphi_H(z) = 2 z_0 + z_1$ on `Fin 2 → ℝ`. -/
def planarAmpleFunctional : Module.Dual ℝ (Fin 2 → ℝ) where
  toFun z := 2 * z 0 + z 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- Definitional evaluation formula for `PointedCone.planarAmpleFunctional`. -/
@[simp, grind =]
theorem planarAmpleFunctional_apply (z : Fin 2 → ℝ) : planarAmpleFunctional z = 2 * z 0 + z 1 := rfl

/-- On `planarShiftedQuarterCone`, $\varphi_H(z) = 2 z_0 + z_1 = z_0 + (z_0 + z_1) \ge 0$. -/
theorem planarAmpleFunctional_nonneg_of_mem_planarShiftedQuarterCone {z : Fin 2 → ℝ}
    (hz : z ∈ planarShiftedQuarterCone) : 0 ≤ planarAmpleFunctional z := by
  obtain ⟨hz0, hsum⟩ := mem_planarShiftedQuarterCone_iff.mp hz
  rw [planarAmpleFunctional_apply]; linarith

/-- The sum functional $\tilde{\varphi}_H(z) = z_0 + z_1$ exposes the extremal ray
$\mathbb{R} \cdot_+ (1, -1)$ of `planarShiftedQuarterCone`. -/
theorem isSupportingFunctional_planarShiftedQuarterCone_sum :
    planarShiftedQuarterCone.IsSupportingFunctional planarSumFunctional
      (ℝ ∙₊ (![1, -1] : Fin 2 → ℝ)) := by
  rw [isSupportingFunctional_iff]
  refine ⟨fun z hz ↦ hz.2, ?_⟩
  ext z
  simp only [Submodule.mem_inf, mem_planarShiftedQuarterCone_iff, mem_ofSubmodule_iff,
    LinearMap.mem_ker, planarSumFunctional_apply, mem_hull_singleton]
  refine ⟨fun ⟨⟨hz0, _⟩, hsum⟩ ↦ ⟨z 0, hz0, ?_⟩, ?_⟩
  · ext i; fin_cases i
    · simp
    · simp; linarith
  · rintro ⟨r, hr, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨hr, by linarith⟩, by ring⟩

/-- The vector $r_0 = (1, -1)$ generates an extremal ray of `planarShiftedQuarterCone`. -/
theorem isExtremalRayGen_planarShiftedQuarterCone :
    planarShiftedQuarterCone.IsExtremalRayGen (![1, -1] : Fin 2 → ℝ) := by
  rw [isExtremalRayGen_iff]
  refine ⟨fun h ↦ ?_, isSupportingFunctional_planarShiftedQuarterCone_sum.isFaceOf⟩
  have h0 : (![1, -1] : Fin 2 → ℝ) 0 = 0 := congrFun h 0
  norm_num at h0

/-- For $\varphi_K(z) = z_1$, the nonnegative subcone of `planarShiftedQuarterCone` is precisely the
first-quadrant cone `finTwoQuadrantCone` ($\{z \mid 0 \le z_0 \land 0 \le z_1\}$). -/
theorem nonnegSubcone_planarShiftedQuarterCone :
    planarShiftedQuarterCone.nonnegSubcone (LinearMap.proj (1 : Fin 2)) = finTwoQuadrantCone := by
  ext z
  simp only [mem_nonnegSubcone_iff, mem_planarShiftedQuarterCone_iff,
    LinearMap.proj_apply, mem_finTwoQuadrantCone_iff]
  exact ⟨fun ⟨⟨hz0, _⟩, hz1⟩ ↦ ⟨hz0, hz1⟩, fun ⟨hz0, hz1⟩ ↦ ⟨⟨hz0, add_nonneg hz0 hz1⟩, hz1⟩⟩

/-- **Positive `[Nontrivial]` witness for `IsMoriConeDecomp`:** `planarShiftedQuarterCone` admits a
Mori cone decomposition with respect to $\varphi_K(z) = z_1$ and $r_0 = (1, -1)$. -/
theorem isMoriConeDecomp_planarShiftedQuarterCone :
    planarShiftedQuarterCone.IsMoriConeDecomp (LinearMap.proj (1 : Fin 2))
      (fun _ : Fin 1 ↦ (![1, -1] : Fin 2 → ℝ)) := by
  rw [isMoriConeDecomp_iff]
  refine ⟨fun _ ↦ ⟨isExtremalRayGen_planarShiftedQuarterCone, by norm_num⟩, ?_⟩
  refine le_antisymm (fun z hz ↦ ?_) (sup_le (nonnegSubcone_le _ _) ?_)
  · obtain ⟨_, hsum⟩ := mem_planarShiftedQuarterCone_iff.mp hz
    by_cases hz1 : 0 ≤ z 1
    · exact Submodule.mem_sup_left ⟨hz, hz1⟩
    · push Not at hz1
      have hdecomp : z = ![z 0 + z 1, 0] + (-z 1) • (![1, -1] : Fin 2 → ℝ) := by
        ext i; fin_cases i
        · simp
        · simp
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (by simp [hsum]))
        (Submodule.mem_sup_right (PointedCone.smul_mem _ (by linarith) (subset_hull ⟨0, rfl⟩)))
  · exact Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; simp)

/-- **Negative `[Nontrivial]` witness for `IsMoriConeDecomp`:** on `planarShiftedQuarterCone`, the
vertical ray $(0, 1)$ has $\varphi_K(0, 1) = 1 \not< 0$ and fails `IsMoriConeDecomp`. -/
theorem not_isMoriConeDecomp_planarShiftedQuarterCone_pos :
    ¬ planarShiftedQuarterCone.IsMoriConeDecomp (LinearMap.proj (1 : Fin 2))
      (fun _ : Fin 1 ↦ (![0, 1] : Fin 2 → ℝ)) := fun h ↦ by
  have hlt := h.apply_lt_zero 0; norm_num at hlt

/-- **Positive `[Nontrivial]` witness for `IsShiftFiniteRayFamily` on `planarShiftedQuarterCone`:**
with $\varphi_K(z) = z_1$ and $\varphi_H(z) = 2 z_0 + z_1$, the extremal ray $r_0 = (1, -1)$ is
shift-finite. -/
theorem isShiftFiniteRayFamily_planarShiftedQuarterCone :
    IsShiftFiniteRayFamily (LinearMap.proj (1 : Fin 2)) planarAmpleFunctional
      (fun _ : Fin 1 ↦ (![1, -1] : Fin 2 → ℝ)) :=
  IsShiftFiniteRayFamily.of_finite fun _ ↦ by norm_num

/-- On `planarShiftedQuarterCone` with $\varphi_K(z) = z_1$ and $\varphi_H(z) = 2 z_0 + z_1$, the
attained nef scaling threshold equals $\lambda^* = 1$. -/
theorem planarShiftedQuarterCone_threshold_eq_one :
    (-(LinearMap.proj (1 : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ)) ![1, -1] /
        planarAmpleFunctional ![1, -1] = (1 : ℝ)) ∧
      ∀ t : ℝ, (∀ z ∈ planarShiftedQuarterCone,
        0 ≤ ((LinearMap.proj (1 : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ)) +
          t • planarAmpleFunctional) z) ↔ 1 ≤ t := by
  have hval : -(LinearMap.proj (1 : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ)) ![1, -1] /
      planarAmpleFunctional ![1, -1] = (1 : ℝ) := by norm_num
  refine ⟨hval, ?_⟩
  have hNeg : ∃ z ∈ planarShiftedQuarterCone,
      (LinearMap.proj (1 : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ)) z < 0 :=
    ⟨![1, -1], by simp, by norm_num⟩
  obtain ⟨iStar, _, _, hiff, _, _, _, _, _⟩ :=
    isMoriConeDecomp_planarShiftedQuarterCone.exists_extremal_nef_threshold
      isShiftFiniteRayFamily_planarShiftedQuarterCone
      (fun _ hz ↦ planarAmpleFunctional_nonneg_of_mem_planarShiftedQuarterCone hz) hNeg
  have hi0 : iStar = 0 := Subsingleton.elim iStar 0
  subst hi0; intro t; rw [hiff t, hval]

/-- **Negative `[Nontrivial]` witness for `IsShiftFiniteRayFamily` on `planarShiftedQuarterCone`:**
the boundary-degenerate functional $\tilde{\varphi}_H(z) = z_0 + z_1$ is nonnegative on
`planarShiftedQuarterCone` yet vanishes at $r_0 = (1, -1) \ne 0$, failing `IsShiftFiniteRayFamily`.
-/
theorem not_isShiftFiniteRayFamily_planarShiftedQuarterCone_sum :
    ¬ IsShiftFiniteRayFamily (LinearMap.proj (1 : Fin 2)) planarSumFunctional
      (fun _ : Fin 1 ↦ (![1, -1] : Fin 2 → ℝ)) := by
  rw [isShiftFiniteRayFamily_iff]; rintro ⟨hpos, _⟩
  have h0 := hpos 0; norm_num at h0

/-- **Countable accumulating `[Nontrivial]` witness for `IsShiftFiniteRayFamily`:** in `Fin 2 → ℝ`,
the infinite family $r_m = (m + 1, -1)$ ($m \in \mathbb{N}$) has $\varphi_K(r_m) = -1 < 0$ and
slopes $1 / (m + 1) \to 0$, yet every shifted sublevel set $I_\varepsilon$ ($\varepsilon > 0$) is
finite. -/
theorem isShiftFiniteRayFamily_accumulatingNat :
    IsShiftFiniteRayFamily (LinearMap.proj (1 : Fin 2)) (LinearMap.proj (0 : Fin 2))
      (fun m : ℕ ↦ (![(m : ℝ) + 1, -1] : Fin 2 → ℝ)) := by
  rw [isShiftFiniteRayFamily_iff]
  refine ⟨fun m ↦ ?_, fun ε hε ↦ ?_⟩
  · simpa only [LinearMap.proj_apply, Matrix.cons_val_zero] using
      (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  refine (Set.finite_le_nat ⌊1 / ε⌋₊).subset fun m hm ↦ ?_
  rw [mem_shiftRaySet_iff] at hm
  simp only [LinearMap.proj_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_zero] at hm
  exact Nat.le_floor ((le_div_iff₀ hε).mpr (by nlinarith))

/-- **Countable non-shift-finite `[Nontrivial]` witness:** in `Fin 2 → ℝ`, a constant negative ray
family $r_m = (1, -1)$ ($m \in \mathbb{N}$) satisfies $\varphi_H(r_m) = 1 > 0$ for all $m$, yet its
shifted sublevel set at $\varepsilon = 1 / 2$ equals $\mathbb{N}$ and is infinite. -/
theorem not_isShiftFiniteRayFamily_constNat :
    ¬ IsShiftFiniteRayFamily (LinearMap.proj (1 : Fin 2)) (LinearMap.proj (0 : Fin 2))
      (fun _ : ℕ ↦ (![1, -1] : Fin 2 → ℝ)) := by
  rw [isShiftFiniteRayFamily_iff]; rintro ⟨_, hfin⟩
  have hhalf := hfin (1 / 2) (by norm_num)
  have huniv : shiftRaySet (LinearMap.proj (1 : Fin 2)) (LinearMap.proj (0 : Fin 2))
      (fun _ : ℕ ↦ (![1, -1] : Fin 2 → ℝ)) (1 / 2 : ℝ) = Set.univ := by
    ext m
    simp only [mem_shiftRaySet_iff, LinearMap.proj_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Set.mem_univ, iff_true]
    norm_num
  exact Set.infinite_univ (huniv ▸ hhalf)

end PointedCone
