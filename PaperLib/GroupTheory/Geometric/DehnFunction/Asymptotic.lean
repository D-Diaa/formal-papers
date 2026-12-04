module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Dominance, Equivalence, and Superadditive Closure

This module develops the order-theoretic and analytic machinery used to compare Dehn functions and
other filling invariants of finitely presented groups:

* **Asymptotic dominance and equivalence** (`PaperLib.Group.AsymptoticallyDominates`,
  `PaperLib.Group.AsymptoticallyEquivalent`, and their extended-natural-number counterparts
  `PaperLib.Group.AsymptoticallyDominatesENat`, `PaperLib.Group.AsymptoticallyEquivalentENat`):
  $f \preccurlyeq g$ holds when there exists $C > 0$ such that
  $f(n) \le C\, g(Cn + C) + Cn + C$ for all $n \in \mathbb{N}$. On non-decreasing functions,
  $\preccurlyeq$ is a preorder and $\simeq$ is an equivalence relation.
* **Superadditivity and superadditive closure** (`PaperLib.Group.IsSuperadditive`,
  `PaperLib.Group.IsSuperadditiveNat`, `PaperLib.Group.superadditiveClosure`):
  $f : \mathbb{N} \to \mathbb{N}$ (or $\mathbb{N} \to \mathbb{R}$) is superadditive if
  $f(m + n) \ge f(m) + f(n)$ for all $m, n$. For functions $f : \mathbb{N} \to \mathbb{N}$ with
  $f(0) = 0$, the superadditive closure $\overline{f}(n)$ is the pointwise least superadditive
  majorant of $f$, realized explicitly as the maximum of $\sum_{i=1}^r f(n_i)$ over nonempty
  decompositions $n_1 + \cdots + n_r = n$ (equivalently positive compositions for $n \ge 1$).
* **Dyadic Farey summation bounds**: for a non-decreasing function $f : \mathbb{N} \to \mathbb{N}$
  with $f(0) = 0$, both the general $\overline{f}(n) \cdot \lceil \log_2(n + 2) \rceil$ bound and
  the sharp $O(f(Cn))$ collapse when $n \mapsto (f(n) : \mathbb{R}) / n$ is superadditive on
  positive integers.

## Main definitions

* `PaperLib.Group.AsymptoticallyDominates`, `PaperLib.Group.AsymptoticallyEquivalent`,
  `PaperLib.Group.AsymptoticallyDominatesENat`, `PaperLib.Group.AsymptoticallyEquivalentENat`:
  asymptotic comparison and equivalence relations on `ℕ → ℕ` and `ℕ → ℕ∞`.
* `PaperLib.Group.IsSuperadditive`, `PaperLib.Group.IsSuperadditiveNat`:
  superadditivity predicates for `ℕ → ℝ` and `ℕ → ℕ`.
* `PaperLib.Group.superadditiveClosure`: the pointwise smallest superadditive majorant
  $\overline{f}$ of a function `f : ℕ → ℕ`.
* `PaperLib.Group.natLogFactor`: discrete logarithmic factor $\lfloor \log_2(n + 2) \rfloor + 1$.

## Main results

* `PaperLib.Group.equivalence_asymptoticallyEquivalent_on_monotone`: $\simeq$ is an equivalence
  relation on non-decreasing functions `ℕ → ℕ`.
* `PaperLib.Group.asymptoticallyDominates_max_iff`,
  `PaperLib.Group.asymptoticallyEquivalent_max_of_equiv`:
  behavior of $\preccurlyeq$ and $\simeq$ under finite maxima.
* `PaperLib.Group.le_superadditiveClosure`,
  `PaperLib.Group.isSuperadditiveNat_superadditiveClosure`,
  `PaperLib.Group.superadditiveClosure_le_of_isSuperadditiveNat`,
  `PaperLib.Group.superadditiveClosure_mono`, `PaperLib.Group.superadditiveClosure_mul_le`,
  `PaperLib.Group.asymptoticallyEquivalent_superadditiveClosure`:
  characterization, scaling, and asymptotic invariance of $\overline{f}$.
* `PaperLib.Group.dyadicSum_le_of_superadditive_div`,
  `PaperLib.Group.dyadicSum_le_superadditiveClosure_mul`,
  `PaperLib.Group.asymptoticallyEquivalent_mul_natLogFactor_ceil_log`:
  dyadic Farey-triangulation sum bounds for Dehn function estimates.

## References

* M. Gromov, *Hyperbolic Groups*, in *Essays in Group Theory*, MSRI Publications 8, Springer,
  New York, 1987, pp. 75–263. `doi:10.1007/978-1-4613-9586-7_3`
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, Berlin, 1999.
  `doi:10.1007/978-3-662-12494-9`, ISBN `978-3-642-08399-0`
* M. R. Bridson, *The geometry of the word problem*, in *Invitations to Geometry and Topology*,
  Oxford University Press, 2002, pp. 29–91. `doi:10.1093/oso/9780198507727.003.0002`
-/

public section

namespace PaperLib

namespace Group

/-! ### 1. Asymptotic Dominance and Equivalence -/

section Asymptotic

/-- Asymptotic dominance $f \preccurlyeq g$ for functions `ℕ → ℕ`: there exists $C > 0$ such that
$f(n) \le C\, g(Cn + C) + Cn + C$ for all $n \in \mathbb{N}$. -/
@[expose]
def AsymptoticallyDominates (f g : ℕ → ℕ) : Prop :=
  ∃ C > 0, ∀ n : ℕ, f n ≤ C * g (C * n + C) + C * n + C

/-- Unfolding lemma for `PaperLib.Group.AsymptoticallyDominates`. -/
lemma asymptoticallyDominates_def (f g : ℕ → ℕ) :
    AsymptoticallyDominates f g = (∃ C > 0, ∀ n : ℕ, f n ≤ C * g (C * n + C) + C * n + C) := rfl

/-- Characterization lemma for `PaperLib.Group.AsymptoticallyDominates`. -/
@[grind =]
lemma asymptoticallyDominates_iff {f g : ℕ → ℕ} :
    AsymptoticallyDominates f g ↔ ∃ C > 0, ∀ n : ℕ, f n ≤ C * g (C * n + C) + C * n + C := Iff.rfl

/-- Asymptotic equivalence $f \simeq g$ of functions `ℕ → ℕ`: mutual asymptotic dominance
$f \preccurlyeq g$ and $g \preccurlyeq f$. -/
@[expose]
def AsymptoticallyEquivalent (f g : ℕ → ℕ) : Prop :=
  AsymptoticallyDominates f g ∧ AsymptoticallyDominates g f

/-- Unfolding lemma for `PaperLib.Group.AsymptoticallyEquivalent`. -/
lemma asymptoticallyEquivalent_def (f g : ℕ → ℕ) :
    AsymptoticallyEquivalent f g = (AsymptoticallyDominates f g ∧ AsymptoticallyDominates g f) :=
  rfl

/-- Characterization lemma for `PaperLib.Group.AsymptoticallyEquivalent`. -/
@[grind =]
lemma asymptoticallyEquivalent_iff {f g : ℕ → ℕ} :
    AsymptoticallyEquivalent f g ↔ AsymptoticallyDominates f g ∧ AsymptoticallyDominates g f :=
  Iff.rfl

/-- Asymptotic dominance $f \preccurlyeq g$ for extended-natural-number functions `ℕ → ℕ∞`. -/
@[expose]
def AsymptoticallyDominatesENat (f g : ℕ → ℕ∞) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n + C) + (C : ℕ∞) * n + C

/-- Unfolding lemma for `PaperLib.Group.AsymptoticallyDominatesENat`. -/
lemma asymptoticallyDominatesENat_def (f g : ℕ → ℕ∞) :
    AsymptoticallyDominatesENat f g =
      (∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n + C) + (C : ℕ∞) * n + C) := rfl

/-- Characterization lemma for `PaperLib.Group.AsymptoticallyDominatesENat`. -/
@[grind =]
lemma asymptoticallyDominatesENat_iff {f g : ℕ → ℕ∞} :
    AsymptoticallyDominatesENat f g ↔
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n + C) + (C : ℕ∞) * n + C := Iff.rfl

/-- Asymptotic equivalence $f \simeq g$ for extended-natural-number functions `ℕ → ℕ∞`. -/
@[expose]
def AsymptoticallyEquivalentENat (f g : ℕ → ℕ∞) : Prop :=
  AsymptoticallyDominatesENat f g ∧ AsymptoticallyDominatesENat g f

/-- Characterization lemma for `PaperLib.Group.AsymptoticallyEquivalentENat`. -/
@[grind =]
lemma asymptoticallyEquivalentENat_iff {f g : ℕ → ℕ∞} :
    AsymptoticallyEquivalentENat f g ↔
      AsymptoticallyDominatesENat f g ∧ AsymptoticallyDominatesENat g f := Iff.rfl

/-- `AsymptoticallyDominatesENat` coincides with `AsymptoticallyDominates` on `ℕ`-valued functions
cast into `ℕ∞`. -/
lemma asymptoticallyDominatesENat_coe_iff {f g : ℕ → ℕ} :
    AsymptoticallyDominatesENat (fun n ↦ (f n : ℕ∞)) (fun n ↦ (g n : ℕ∞)) ↔
      AsymptoticallyDominates f g := by
  constructor <;> rintro ⟨C, hC, hle⟩ <;> refine ⟨C, hC, fun n ↦ ?_⟩
  · have hn := hle n; dsimp only at hn; exact_mod_cast hn
  · have hn := hle n; dsimp only; exact_mod_cast hn

/-- `AsymptoticallyEquivalentENat` coincides with `AsymptoticallyEquivalent` on `ℕ`-valued functions
cast into `ℕ∞`. -/
lemma asymptoticallyEquivalentENat_coe_iff {f g : ℕ → ℕ} :
    AsymptoticallyEquivalentENat (fun n ↦ (f n : ℕ∞)) (fun n ↦ (g n : ℕ∞)) ↔
      AsymptoticallyEquivalent f g := by
  rw [asymptoticallyEquivalentENat_iff, asymptoticallyEquivalent_iff,
    asymptoticallyDominatesENat_coe_iff, asymptoticallyDominatesENat_coe_iff]

/-- Reflexivity of `AsymptoticallyDominatesENat` on monotone functions. -/
lemma AsymptoticallyDominatesENat.refl_of_monotone {f : ℕ → ℕ∞} (hf : Monotone f) :
    AsymptoticallyDominatesENat f f :=
  ⟨1, Nat.one_pos, fun n ↦ calc
    f n ≤ (1 : ℕ∞) * f (1 * n + 1) := by simpa using hf (show n ≤ 1 * n + 1 by omega)
    _ ≤ (1 : ℕ∞) * f (1 * n + 1) + (1 : ℕ∞) * n + 1 := le_trans le_self_add le_self_add⟩

/-- Transitivity of `AsymptoticallyDominatesENat` when the target function is monotone. -/
lemma AsymptoticallyDominatesENat.trans_of_monotone {f g h : ℕ → ℕ∞}
    (hfg : AsymptoticallyDominatesENat f g) (hgh : AsymptoticallyDominatesENat g h)
    (hh : Monotone h) : AsymptoticallyDominatesENat f h := by
  rcases hfg with ⟨C₁, hC₁, hf⟩
  rcases hgh with ⟨C₂, hC₂, hg⟩
  let C₃ := C₁ * C₂ * C₁ + C₁ * C₂ + C₁ + C₂
  refine ⟨C₃, by positivity, fun n ↦ ?_⟩
  have h1 : C₁ * C₂ ≤ C₃ := by dsimp [C₃]; omega
  have h3 : (C₁ * C₂ : ℕ∞) ≤ C₃ := Nat.cast_le.mpr h1
  have h4 : (C₁ * C₂ * C₁ + C₁ : ℕ∞) ≤ C₃ := Nat.cast_le.mpr (by dsimp [C₃]; omega)
  have h5 : (C₁ * C₂ * C₁ + C₁ * C₂ + C₁ : ℕ∞) ≤ C₃ := Nat.cast_le.mpr (by dsimp [C₃]; omega)
  have hh_le : h (C₂ * (C₁ * n + C₁) + C₂) ≤ h (C₃ * n + C₃) := hh <| by
    have h2 : C₁ * C₂ + C₂ ≤ C₃ := by dsimp [C₃]; omega
    calc C₂ * (C₁ * n + C₁) + C₂ = (C₁ * C₂) * n + (C₁ * C₂ + C₂) := by ring
      _ ≤ C₃ * n + C₃ := Nat.add_le_add (Nat.mul_le_mul_right n h1) h2
  calc f n
    _ ≤ (C₁ : ℕ∞) * g (C₁ * n + C₁) + (C₁ : ℕ∞) * n + C₁ := hf n
    _ ≤ (C₁ : ℕ∞) * ((C₂ : ℕ∞) * h (C₃ * n + C₃) +
          (C₂ : ℕ∞) * (C₁ * n + C₁ : ℕ) + C₂) + (C₁ : ℕ∞) * n + C₁ := by
      gcongr; exact (hg _).trans (by gcongr)
    _ = ((C₁ : ℕ∞) * C₂) * h (C₃ * n + C₃) +
          ((C₁ : ℕ∞) * C₂ * C₁ + C₁) * n + ((C₁ : ℕ∞) * C₂ * C₁ + C₁ * C₂ + C₁) := by
      push_cast; ring
    _ ≤ (C₃ : ℕ∞) * h (C₃ * n + C₃) + (C₃ : ℕ∞) * n + C₃ := by gcongr

/-- Reflexivity of `AsymptoticallyDominates` on monotone functions `ℕ → ℕ`. -/
lemma AsymptoticallyDominates.refl_of_monotone {f : ℕ → ℕ} (hf : Monotone f) :
    AsymptoticallyDominates f f :=
  ⟨1, Nat.one_pos, fun n ↦ by have := hf (show n ≤ 1 * n + 1 by omega); omega⟩

/-- Pointwise dominance implies asymptotic dominance for monotone target functions. -/
lemma AsymptoticallyDominates.of_le {f g : ℕ → ℕ} (hg : Monotone g) (hle : ∀ n, f n ≤ g n) :
    AsymptoticallyDominates f g :=
  ⟨1, Nat.one_pos, fun n ↦ by
    have := (hle n).trans (hg (show n ≤ 1 * n + 1 by omega))
    omega⟩

/-- Transitivity of `AsymptoticallyDominates` when the target function is monotone. -/
lemma AsymptoticallyDominates.trans_of_monotone {f g h : ℕ → ℕ}
    (hfg : AsymptoticallyDominates f g) (hgh : AsymptoticallyDominates g h) (hh : Monotone h) :
    AsymptoticallyDominates f h :=
  asymptoticallyDominatesENat_coe_iff.mp <|
    (asymptoticallyDominatesENat_coe_iff.mpr hfg).trans_of_monotone
      (asymptoticallyDominatesENat_coe_iff.mpr hgh) fun _ _ hab ↦ Nat.cast_le.mpr (hh hab)

/-- Symmetry of `AsymptoticallyEquivalent`. -/
lemma AsymptoticallyEquivalent.symm {f g : ℕ → ℕ} (h : AsymptoticallyEquivalent f g) :
    AsymptoticallyEquivalent g f := ⟨h.2, h.1⟩

/-- Reflexivity of `AsymptoticallyEquivalent` on monotone functions. -/
lemma AsymptoticallyEquivalent.refl_of_monotone {f : ℕ → ℕ} (hf : Monotone f) :
    AsymptoticallyEquivalent f f :=
  ⟨AsymptoticallyDominates.refl_of_monotone hf, AsymptoticallyDominates.refl_of_monotone hf⟩

/-- Transitivity of `AsymptoticallyEquivalent` on monotone functions. -/
lemma AsymptoticallyEquivalent.trans_of_monotone {f g h : ℕ → ℕ}
    (hf : Monotone f) (hh : Monotone h)
    (hfg : AsymptoticallyEquivalent f g) (hgh : AsymptoticallyEquivalent g h) :
    AsymptoticallyEquivalent f h :=
  ⟨hfg.1.trans_of_monotone hgh.1 hh, hgh.2.trans_of_monotone hfg.2 hf⟩

/-- `AsymptoticallyEquivalent` defines an equivalence relation on non-decreasing functions
`ℕ → ℕ`. -/
theorem equivalence_asymptoticallyEquivalent_on_monotone :
    Equivalence (fun f g : { f : ℕ → ℕ // Monotone f } ↦ AsymptoticallyEquivalent f.1 g.1) where
  refl f := AsymptoticallyEquivalent.refl_of_monotone f.2
  symm h := h.symm
  trans {f _ h} hfg hgh := AsymptoticallyEquivalent.trans_of_monotone f.2 h.2 hfg hgh

/-- Congruence of `AsymptoticallyDominates` on the left under `AsymptoticallyEquivalent`. -/
lemma AsymptoticallyEquivalent.dominates_congr_left {f g h : ℕ → ℕ}
    (heq : AsymptoticallyEquivalent f g) (hh : Monotone h) :
    AsymptoticallyDominates f h ↔ AsymptoticallyDominates g h :=
  ⟨fun hf ↦ heq.2.trans_of_monotone hf hh, fun hg ↦ heq.1.trans_of_monotone hg hh⟩

/-- Congruence of `AsymptoticallyDominates` on the right under `AsymptoticallyEquivalent`. -/
lemma AsymptoticallyEquivalent.dominates_congr_right {f g h : ℕ → ℕ}
    (hg : Monotone g) (hh : Monotone h) (heq : AsymptoticallyEquivalent g h) :
    AsymptoticallyDominates f g ↔ AsymptoticallyDominates f h :=
  ⟨fun hfg ↦ hfg.trans_of_monotone heq.1 hh, fun hfh ↦ hfh.trans_of_monotone heq.2 hg⟩

/-- If $f_1 \preccurlyeq g$ and $f_2 \preccurlyeq g$ with $g$ monotone, then
$(n \mapsto \max(f_1(n), f_2(n))) \preccurlyeq g$. -/
lemma asymptoticallyDominates_max_left {f₁ f₂ g : ℕ → ℕ} (hg : Monotone g)
    (h₁ : AsymptoticallyDominates f₁ g) (h₂ : AsymptoticallyDominates f₂ g) :
    AsymptoticallyDominates (fun n ↦ max (f₁ n) (f₂ n)) g := by
  rcases h₁ with ⟨C₁, hC₁, hf₁⟩
  rcases h₂ with ⟨C₂, _, hf₂⟩
  let C := max C₁ C₂
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n ↦ ?_⟩
  have h1 : C₁ ≤ C := le_max_left _ _
  have h2 : C₂ ≤ C := le_max_right _ _
  refine max_le ?_ ?_
  · calc f₁ n ≤ C₁ * g (C₁ * n + C₁) + C₁ * n + C₁ := hf₁ n
      _ ≤ C * g (C * n + C) + C * n + C := by
        gcongr
        exact hg (by gcongr)
  · calc f₂ n ≤ C₂ * g (C₂ * n + C₂) + C₂ * n + C₂ := hf₂ n
      _ ≤ C * g (C * n + C) + C * n + C := by
        gcongr
        exact hg (by gcongr)

/-- If $f_1 \preccurlyeq g$ and $f_2 \preccurlyeq g$ with $g$ monotone, then
$(n \mapsto f_1(n) + f_2(n)) \preccurlyeq g$. -/
lemma asymptoticallyDominates_add_left {f₁ f₂ g : ℕ → ℕ} (hg : Monotone g)
    (h₁ : AsymptoticallyDominates f₁ g) (h₂ : AsymptoticallyDominates f₂ g) :
    AsymptoticallyDominates (fun n ↦ f₁ n + f₂ n) g := by
  rcases h₁ with ⟨C₁, hC₁, hf₁⟩
  rcases h₂ with ⟨C₂, hC₂, hf₂⟩
  let C := C₁ + C₂
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  have h1 : g (C₁ * n + C₁) ≤ g (C * n + C) := hg (by dsimp [C]; nlinarith)
  have h2 : g (C₂ * n + C₂) ≤ g (C * n + C) := hg (by dsimp [C]; nlinarith)
  calc f₁ n + f₂ n
    _ ≤ (C₁ * g (C₁ * n + C₁) + C₁ * n + C₁) + (C₂ * g (C₂ * n + C₂) + C₂ * n + C₂) :=
      add_le_add (hf₁ n) (hf₂ n)
    _ ≤ (C₁ * g (C * n + C) + C₁ * n + C₁) + (C₂ * g (C * n + C) + C₂ * n + C₂) := by gcongr
    _ = C * g (C * n + C) + C * n + C := by dsimp [C]; ring

/-- On monotone functions, $f_1 \preccurlyeq g$ and $f_2 \preccurlyeq g$ holds iff
$\max(f_1, f_2) \preccurlyeq g$. -/
theorem asymptoticallyDominates_max_iff {f₁ f₂ g : ℕ → ℕ} (hg : Monotone g) :
    AsymptoticallyDominates (fun n ↦ max (f₁ n) (f₂ n)) g ↔
      AsymptoticallyDominates f₁ g ∧ AsymptoticallyDominates f₂ g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ asymptoticallyDominates_max_left hg h₁ h₂⟩
  · rcases h with ⟨C, hC, hle⟩
    exact ⟨C, hC, fun n ↦ (le_max_left _ _).trans (hle n)⟩
  · rcases h with ⟨C, hC, hle⟩
    exact ⟨C, hC, fun n ↦ (le_max_right _ _).trans (hle n)⟩

/-- Pairwise asymptotic equivalence transfers to pointwise maxima of monotone functions. -/
theorem asymptoticallyEquivalent_max_of_equiv {f₁ f₂ g₁ g₂ : ℕ → ℕ}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (hg₁ : Monotone g₁) (hg₂ : Monotone g₂)
    (h₁ : AsymptoticallyEquivalent f₁ g₁) (h₂ : AsymptoticallyEquivalent f₂ g₂) :
    AsymptoticallyEquivalent (fun n ↦ max (f₁ n) (f₂ n)) (fun n ↦ max (g₁ n) (g₂ n)) := by
  have hmax_f : Monotone (fun n ↦ max (f₁ n) (f₂ n)) :=
    fun _ _ hmn ↦ max_le_max (hf₁ hmn) (hf₂ hmn)
  have hmax_g : Monotone (fun n ↦ max (g₁ n) (g₂ n)) :=
    fun _ _ hmn ↦ max_le_max (hg₁ hmn) (hg₂ hmn)
  refine ⟨asymptoticallyDominates_max_left hmax_g ?_ ?_,
      asymptoticallyDominates_max_left hmax_f ?_ ?_⟩
  · exact h₁.1.trans_of_monotone (AsymptoticallyDominates.of_le hmax_g fun n ↦ le_max_left _ _)
      hmax_g
  · exact h₂.1.trans_of_monotone (AsymptoticallyDominates.of_le hmax_g fun n ↦ le_max_right _ _)
      hmax_g
  · exact h₁.2.trans_of_monotone (AsymptoticallyDominates.of_le hmax_f fun n ↦ le_max_left _ _)
      hmax_f
  · exact h₂.2.trans_of_monotone (AsymptoticallyDominates.of_le hmax_f fun n ↦ le_max_right _ _)
      hmax_f

/-- Finite-indexed maximum of a family of monotone functions `f : ι → ℕ → ℕ` is asymptotically
dominated by a monotone function `g` iff each coordinate `f i` is dominated by `g`. -/
theorem asymptoticallyDominates_finset_sup_iff {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℕ) {g : ℕ → ℕ} (hg : Monotone g) :
    AsymptoticallyDominates (fun n ↦ s.sup (fun i ↦ f i n)) g ↔
      ∀ i ∈ s, AsymptoticallyDominates (f i) g := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    exact ⟨1, Nat.one_pos, fun n ↦ Nat.zero_le _⟩
  | insert a t _ ih =>
    simp only [Finset.sup_insert, Finset.mem_insert, forall_eq_or_imp]
    rw [← ih]
    exact asymptoticallyDominates_max_iff hg

/-- Every linear function is asymptotically dominated by any function `g : ℕ → ℕ`. -/
lemma asymptoticallyDominates_linear (a b : ℕ) (g : ℕ → ℕ) :
    AsymptoticallyDominates (fun n ↦ a * n + b) g :=
  ⟨a + b + 1, by omega, fun n ↦ by
    dsimp only
    have h1 : a * n ≤ (a + b + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega⟩

/-- If $f(n) \le A \cdot g(B \cdot n + D) + E \cdot n + F$ for all $n$ with $g$ monotone, then
$f \preccurlyeq g$. -/
lemma asymptoticallyDominates_of_linear_bound {f g : ℕ → ℕ} (hg : Monotone g)
    {A B D E F : ℕ} (h : ∀ n, f n ≤ A * g (B * n + D) + E * n + F) :
    AsymptoticallyDominates f g := by
  let C := max (max A B) (max (max D E) (max F 1))
  have hC1 : 1 ≤ C :=
    le_trans (le_max_right F 1) (le_trans (le_max_right (max D E) _) (le_max_right _ _))
  refine ⟨C, lt_of_lt_of_le Nat.one_pos hC1, fun n ↦ ?_⟩
  have hA : A ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB : B ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD : D ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hE : E ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hF : F ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  calc f n ≤ A * g (B * n + D) + E * n + F := h n
    _ ≤ C * g (C * n + C) + C * n + C := by
      gcongr
      exact hg (by gcongr)

/-- Strict separation witness: $n^2$ is not asymptotically dominated by $n$. -/
theorem not_asymptoticallyDominates_sq_id :
    ¬ AsymptoticallyDominates (fun n ↦ n ^ 2) (fun n ↦ n) := by
  rintro ⟨C, _, hC⟩
  have h := hC (C * C + C + 2)
  dsimp only at h
  nlinarith

end Asymptotic

/-! ### 2. Superadditivity and Superadditive Closure -/

section Superadditive

/-- A real-valued function $f : \mathbb{N} \to \mathbb{R}$ is **superadditive** if
$f(m + n) \ge f(m) + f(n)$ for all $m, n \in \mathbb{N}$. -/
@[expose]
def IsSuperadditive (f : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, f m + f n ≤ f (m + n)

/-- Unfolding lemma for `PaperLib.Group.IsSuperadditive`. -/
lemma isSuperadditive_def (f : ℕ → ℝ) :
    IsSuperadditive f = (∀ m n : ℕ, f m + f n ≤ f (m + n)) := rfl

/-- Characterization lemma for `PaperLib.Group.IsSuperadditive`. -/
@[grind =]
lemma isSuperadditive_iff {f : ℕ → ℝ} :
    IsSuperadditive f ↔ ∀ m n : ℕ, f m + f n ≤ f (m + n) := Iff.rfl

/-- A natural-number-valued function $f : \mathbb{N} \to \mathbb{N}$ is **superadditive** if
$f(m + n) \ge f(m) + f(n)$ for all $m, n \in \mathbb{N}$. -/
@[expose]
def IsSuperadditiveNat (f : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, f m + f n ≤ f (m + n)

/-- Unfolding lemma for `PaperLib.Group.IsSuperadditiveNat`. -/
lemma isSuperadditiveNat_def (f : ℕ → ℕ) :
    IsSuperadditiveNat f = (∀ m n : ℕ, f m + f n ≤ f (m + n)) := rfl

/-- Characterization lemma for `PaperLib.Group.IsSuperadditiveNat`. -/
@[grind =]
lemma isSuperadditiveNat_iff {f : ℕ → ℕ} :
    IsSuperadditiveNat f ↔ ∀ m n : ℕ, f m + f n ≤ f (m + n) := Iff.rfl

/-- Compatibility of `IsSuperadditiveNat` with real-valued `IsSuperadditive`. -/
lemma isSuperadditive_natCast_iff {f : ℕ → ℕ} :
    IsSuperadditive (fun n ↦ (f n : ℝ)) ↔ IsSuperadditiveNat f := by
  simp only [isSuperadditive_iff, isSuperadditiveNat_iff]
  exact_mod_cast Iff.rfl

/-- A superadditive function `f : ℕ → ℕ` vanishes at `0`. -/
lemma IsSuperadditiveNat.map_zero {f : ℕ → ℕ} (hf : IsSuperadditiveNat f) : f 0 = 0 := by
  have h := hf 0 0
  rw [Nat.add_zero] at h
  omega

/-- A superadditive function `f : ℕ → ℕ` is monotone. -/
lemma IsSuperadditiveNat.monotone {f : ℕ → ℕ} (hf : IsSuperadditiveNat f) : Monotone f := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact Nat.le_trans (Nat.le_add_right _ _) (hf m k)

/-- A superadditive function `f : ℕ → ℕ` satisfies $k \cdot f(n) \le f(k \cdot n)$. -/
lemma IsSuperadditiveNat.mul_le {f : ℕ → ℕ} (hf : IsSuperadditiveNat f) (k n : ℕ) :
    k * f n ≤ f (k * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (hf (k * n) n)

/-- For a superadditive `f : ℕ → ℝ`, a nonempty finite list sum of values is bounded by `f`
evaluated at the sum of arguments. -/
lemma IsSuperadditive.list_sum_le {f : ℕ → ℝ} (hf : IsSuperadditive f)
    {l : List ℕ} (hl : l ≠ []) : (l.map f).sum ≤ f l.sum := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      have htl := ih (List.cons_ne_nil b tl')
      simp only [List.map_cons, List.sum_cons] at htl ⊢
      linarith [hf a (b + tl'.sum)]

/-- For a superadditive `f : ℕ → ℕ`, a finite list sum of values is bounded by `f` evaluated at the
sum of arguments. -/
lemma IsSuperadditiveNat.list_sum_le {f : ℕ → ℕ} (hf : IsSuperadditiveNat f) (l : List ℕ) :
    (l.map f).sum ≤ f l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (hf a tl.sum)

private def posCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    (List.range (n + 1)).flatMap fun k ↦
      (posCompositions (n - k)).map fun l ↦ (k + 1) :: l

private lemma mem_posCompositions_iff (n : ℕ) (l : List ℕ) :
    l ∈ posCompositions n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [posCompositions, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => rfl
        | cons a tl =>
          have ha := hpos a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
    | succ m =>
      simp only [posCompositions, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨k, hk, tl, htl, rfl⟩
        have htl' := (ih (m - k) (by omega) tl).mp htl
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact htl'.1 x hx'
        · simp only [List.sum_cons, htl'.2]; omega
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a tl =>
          have ha : 0 < a := hpos a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          refine ⟨a - 1, by omega, tl, ?_, by congr 1; omega⟩
          have hsub : m - (a - 1) = tl.sum := by omega
          rw [hsub]
          exact (ih tl.sum (by omega) tl).mpr
            ⟨fun x hx ↦ hpos x (List.mem_cons_of_mem a hx), rfl⟩

/-- The **superadditive closure** $\overline{f} : \mathbb{N} \to \mathbb{N}$ of a function
$f : \mathbb{N} \to \mathbb{N}$, defined by
$$\overline{f}(n) = \max\Bigl\{\sum_{i=1}^r f(n_i) \;\Big|\; n_1 + \cdots + n_r = n,\;
n_i \ge 1\Bigr\}$$
for $n \ge 1$ and $\overline{f}(0) = 0$. When $f(0) = 0$, this equals the pointwise smallest
superadditive function majorizing $f$ and coincides with the maximum over all decompositions
$n_1 + \cdots + n_r = n$ with $n_i \in \mathbb{N}$. -/
def superadditiveClosure (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((posCompositions n).map fun l ↦ (l.map f).sum).foldr max 0

private lemma le_foldr_max_zero {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private lemma exists_mem_eq_foldr_max_zero {l : List ℕ} (hl : l ≠ []) :
    ∃ a ∈ l, a = l.foldr max 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, by simp⟩
    | cons y ys =>
      obtain ⟨a, ha, heq⟩ := ih (List.cons_ne_nil y ys)
      by_cases h : x ≤ (y :: ys).foldr max 0
      · refine ⟨a, List.mem_cons_of_mem x ha, ?_⟩
        change a = max x ((y :: ys).foldr max 0)
        rw [heq, max_eq_right h]
      · refine ⟨x, List.mem_cons_self, ?_⟩
        change x = max x ((y :: ys).foldr max 0)
        rw [max_eq_left (Nat.le_of_not_le h)]

/-- At `n = 0`, `superadditiveClosure f 0 = 0`. -/
@[simp, grind =]
lemma superadditiveClosure_zero (f : ℕ → ℕ) : superadditiveClosure f 0 = 0 := by
  simp [superadditiveClosure, posCompositions]

/-- For any positive composition `l` of `n`, `(l.map f).sum ≤ superadditiveClosure f n`. -/
lemma list_sum_le_superadditiveClosure_of_pos (f : ℕ → ℕ) {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) : (l.map f).sum ≤ superadditiveClosure f l.sum := by
  refine le_foldr_max_zero ?_
  exact List.mem_map.mpr ⟨l, (mem_posCompositions_iff l.sum l).mpr ⟨hpos, rfl⟩, rfl⟩

/-- When $f(0) = 0$, every decomposition $l$ satisfies
`(l.map f).sum ≤ superadditiveClosure f l.sum`. -/
lemma list_sum_le_superadditiveClosure {f : ℕ → ℕ} (hf0 : f 0 = 0) (l : List ℕ) :
    (l.map f).sum ≤ superadditiveClosure f l.sum := by
  have hsum : (l.filter (fun x ↦ decide (0 < x))).sum = l.sum := by
    induction l with
    | nil => rfl
    | cons a tl ih =>
      by_cases ha : 0 < a
      · simp [ha, ih]
      · have ha0 : a = 0 := by omega
        simp [ha0, ih]
  have hfsum : ((l.filter (fun x ↦ decide (0 < x))).map f).sum = (l.map f).sum := by
    clear hsum
    induction l with
    | nil => rfl
    | cons a tl ih =>
      by_cases ha : 0 < a
      · simp [ha, ih]
      · have ha0 : a = 0 := by omega
        simp [ha0, hf0, ih]
  rw [← hsum, ← hfsum]
  exact list_sum_le_superadditiveClosure_of_pos f fun x hx ↦ by
    have := (List.mem_filter.mp hx).2
    simpa using this

/-- Every value `superadditiveClosure f n` is attained by a positive composition of `n`. -/
lemma exists_posComposition_eq_superadditiveClosure (f : ℕ → ℕ) (n : ℕ) :
    ∃ l : List ℕ, (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ (l.map f).sum = superadditiveClosure f n := by
  have hne : ((posCompositions n).map fun l ↦ (l.map f).sum) ≠ [] := by
    intro hemp
    have hcomp_ne : posCompositions n ≠ [] := by
      cases n with
      | zero => simp [posCompositions]
      | succ m =>
        intro h0
        have hmem : [m + 1] ∈ posCompositions (m + 1) :=
          (mem_posCompositions_iff (m + 1) [m + 1]).mpr ⟨by simp, by simp⟩
        rw [h0] at hmem
        cases hmem
    exact hcomp_ne (List.map_eq_nil_iff.mp hemp)
  obtain ⟨a, ha, heq⟩ := exists_mem_eq_foldr_max_zero hne
  rcases List.mem_map.mp ha with ⟨l, hl, rfl⟩
  have ⟨hpos, hsum⟩ := (mem_posCompositions_iff n l).mp hl
  exact ⟨l, hpos, hsum, heq⟩

/-- When $f(0) = 0$, the superadditive closure majorizes $f$: $f(n) \le \overline{f}(n)$ for all
$n \in \mathbb{N}$. -/
theorem le_superadditiveClosure {f : ℕ → ℕ} (hf0 : f 0 = 0) (n : ℕ) :
    f n ≤ superadditiveClosure f n := by
  simpa using list_sum_le_superadditiveClosure hf0 [n]

/-- For positive $n$, $f(n) \le \overline{f}(n)$ holds without assuming $f(0) = 0$. -/
lemma le_superadditiveClosure_of_pos (f : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    f n ≤ superadditiveClosure f n := by
  simpa using list_sum_le_superadditiveClosure_of_pos f (l := [n]) (by simpa using hn)

/-- The superadditive closure $\overline{f}$ is superadditive. -/
theorem isSuperadditiveNat_superadditiveClosure (f : ℕ → ℕ) :
    IsSuperadditiveNat (superadditiveClosure f) := by
  intro m n
  obtain ⟨l₁, hp₁, hs₁, he₁⟩ := exists_posComposition_eq_superadditiveClosure f m
  obtain ⟨l₂, hp₂, hs₂, he₂⟩ := exists_posComposition_eq_superadditiveClosure f n
  rw [← he₁, ← he₂, ← hs₁, ← hs₂, ← List.sum_append, ← List.sum_append, ← List.map_append]
  exact list_sum_le_superadditiveClosure_of_pos f fun x hx ↦
    (List.mem_append.mp hx).elim (hp₁ x) (hp₂ x)

private lemma list_map_sum_le_of_le {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (l : List ℕ) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (hfg a) ih

/-- The superadditive closure $\overline{f}$ is the pointwise smallest superadditive majorant of
$f$: if $g$ is superadditive and $f \le g$, then $\overline{f} \le g$. -/
theorem superadditiveClosure_le_of_isSuperadditiveNat {f g : ℕ → ℕ}
    (hg : IsSuperadditiveNat g) (hfg : ∀ n, f n ≤ g n) (n : ℕ) :
    superadditiveClosure f n ≤ g n := by
  obtain ⟨l, _, hsum, heq⟩ := exists_posComposition_eq_superadditiveClosure f n
  rw [← heq, ← hsum]
  exact (list_map_sum_le_of_le hfg l).trans (hg.list_sum_le l)

/-- If `f` is already superadditive, then `superadditiveClosure f = f`. -/
lemma superadditiveClosure_eq_self {f : ℕ → ℕ} (hf : IsSuperadditiveNat f) :
    superadditiveClosure f = f := by
  funext n
  exact le_antisymm (superadditiveClosure_le_of_isSuperadditiveNat hf (fun _ ↦ le_rfl) n)
    (le_superadditiveClosure hf.map_zero n)

/-- `superadditiveClosure f` is monotone in `n`. -/
lemma superadditiveClosure_mono (f : ℕ → ℕ) : Monotone (superadditiveClosure f) :=
  (isSuperadditiveNat_superadditiveClosure f).monotone

/-- `superadditiveClosure` is monotone in `f`. -/
lemma superadditiveClosure_mono_fun {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (n : ℕ) :
    superadditiveClosure f n ≤ superadditiveClosure g n := by
  obtain ⟨l, hpos, hsum, heq⟩ := exists_posComposition_eq_superadditiveClosure f n
  rw [← heq, ← hsum]
  exact (list_map_sum_le_of_le hfg l).trans (list_sum_le_superadditiveClosure_of_pos g hpos)

/-- Scaling property of the superadditive closure: $k \cdot \overline{f}(n) \le
\overline{f}(k \cdot n)$. -/
lemma superadditiveClosure_mul_le (f : ℕ → ℕ) (k n : ℕ) :
    k * superadditiveClosure f n ≤ superadditiveClosure f (k * n) :=
  (isSuperadditiveNat_superadditiveClosure f).mul_le k n

private lemma list_map_mul_sum (k : ℕ) (l : List ℕ) :
    (l.map fun x ↦ k * x).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- Superadditive closure preserves asymptotic dominance whenever the target function is monotone
and vanishes at `0`. -/
theorem asymptoticallyDominates_superadditiveClosure {f g : ℕ → ℕ}
    (hg0 : g 0 = 0) (hg : Monotone g)
    (hfg : AsymptoticallyDominates f g) :
    AsymptoticallyDominates (superadditiveClosure f) (superadditiveClosure g) := by
  rcases hfg with ⟨C, hC, hle⟩
  refine ⟨2 * C, by omega, fun n ↦ ?_⟩
  obtain ⟨l, hpos, hsum, heq⟩ := exists_posComposition_eq_superadditiveClosure f n
  rw [← heq]
  have hstep : ∀ x ∈ l, f x ≤ C * superadditiveClosure g (2 * C * x) + 2 * C * x := by
    intro x hx
    have hx1 : 1 ≤ x := hpos x hx
    have harg : C * x + C ≤ 2 * C * x := by nlinarith
    calc f x ≤ C * g (C * x + C) + C * x + C := hle x
      _ ≤ C * g (2 * C * x) + C * x + C := by gcongr; exact hg harg
      _ ≤ C * superadditiveClosure g (2 * C * x) + 2 * C * x := by
        have h1 : g (2 * C * x) ≤ superadditiveClosure g (2 * C * x) :=
          le_superadditiveClosure hg0 _
        nlinarith
  have hsum_le : (l.map f).sum ≤
      C * (l.map fun x ↦ superadditiveClosure g (2 * C * x)).sum + 2 * C * l.sum := by
    clear heq hsum
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hstep a List.mem_cons_self
      have htl := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hstep x (List.mem_cons_of_mem a hx))
      linarith
  have hsuper : (l.map fun x ↦ superadditiveClosure g (2 * C * x)).sum ≤
      superadditiveClosure g (2 * C * l.sum) := by
    have hmap : (l.map fun x ↦ superadditiveClosure g (2 * C * x)) =
        (l.map fun x ↦ 2 * C * x).map (superadditiveClosure g) := by
      rw [List.map_map]; rfl
    rw [hmap, ← list_map_mul_sum (2 * C) l]
    exact (isSuperadditiveNat_superadditiveClosure g).list_sum_le _
  have hmono : superadditiveClosure g (2 * C * n) ≤
      superadditiveClosure g (2 * C * n + 2 * C) :=
    superadditiveClosure_mono g (by omega)
  rw [hsum] at hsum_le hsuper
  calc (l.map f).sum
    _ ≤ C * superadditiveClosure g (2 * C * n) + 2 * C * n := by
      have := Nat.mul_le_mul_left C hsuper; omega
    _ ≤ (2 * C) * superadditiveClosure g (2 * C * n + 2 * C) + (2 * C) * n + (2 * C) := by
      have h1 : C * superadditiveClosure g (2 * C * n) ≤
          (2 * C) * superadditiveClosure g (2 * C * n + 2 * C) :=
        Nat.mul_le_mul (by omega) hmono
      omega

/-- Superadditive closure preserves asymptotic equivalence for monotone functions vanishing at
`0`. -/
theorem asymptoticallyEquivalent_superadditiveClosure {f g : ℕ → ℕ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf : Monotone f) (hg : Monotone g)
    (heq : AsymptoticallyEquivalent f g) :
    AsymptoticallyEquivalent (superadditiveClosure f) (superadditiveClosure g) :=
  ⟨asymptoticallyDominates_superadditiveClosure hg0 hg heq.1,
    asymptoticallyDominates_superadditiveClosure hf0 hf heq.2⟩

end Superadditive

/-! ### 3. Dyadic Farey Summation Bounds -/

section DyadicBounds

/-- **Superadditive-quotient dyadic collapse**: if $f : \mathbb{N} \to \mathbb{N}$ is monotone and
$n \mapsto (f(n) : \mathbb{R}) / n$ is superadditive on $\mathbb{N}$, then for every $A > 0$ and
$k \in \mathbb{N}$,
$$\sum_{i=1}^k 2^{i-1} f(A \cdot 2^{k - i + 2}) \le f(A \cdot 2^{k + 2}).$$ -/
theorem dyadicSum_le_of_superadditive_div {f : ℕ → ℕ} (hf : Monotone f)
    (hdiv : IsSuperadditive (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ))) {A : ℕ} (hA : 0 < A) (k : ℕ) :
    (Finset.Icc 1 k).sum (fun i ↦ 2 ^ (i - 1) * f (A * 2 ^ (k - i + 2))) ≤
      f (A * 2 ^ (k + 2)) := by
  have hsuper_sum : ∀ m : ℕ,
      (Finset.Icc 1 m).sum (fun i ↦ (f (A * 2 ^ (k - i + 2)) : ℝ) / (A * 2 ^ (k - i + 2) : ℝ)) ≤
        (f ((Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) /
          (((Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      calc (f (A * 2 ^ (k - (m + 1) + 2)) : ℝ) / (A * 2 ^ (k - (m + 1) + 2) : ℝ) +
              (Finset.Icc 1 m).sum
                (fun i ↦ (f (A * 2 ^ (k - i + 2)) : ℝ) / (A * 2 ^ (k - i + 2) : ℝ))
        _ ≤ (f (A * 2 ^ (k - (m + 1) + 2)) : ℝ) / (A * 2 ^ (k - (m + 1) + 2) : ℝ) +
              (f ((Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) /
                (((Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ) := by
          linarith
        _ ≤ (f (A * 2 ^ (k - (m + 1) + 2) +
                (Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) /
              ((A * 2 ^ (k - (m + 1) + 2) +
                (Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
            hdiv (A * 2 ^ (k - (m + 1) + 2)) ((Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2)))
  have hgeom : ∀ m : ℕ, m ≤ k →
      (Finset.Icc 1 m).sum (fun i ↦ A * 2 ^ (k - i + 2)) ≤ A * 2 ^ (k + 2) := by
    intro m hm
    have hpow : (Finset.Icc 1 m).sum (fun i ↦ 2 ^ (k - i + 2)) ≤ 2 ^ (k + 2) := by
      clear hsuper_sum hdiv hf hA
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have htight : ∀ r ≤ k,
            (Finset.Icc 1 r).sum (fun i ↦ 2 ^ (k - i + 2)) + 2 ^ (k - r + 2) = 2 ^ (k + 2) := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ihr =>
            have hsp : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnm : r + 1 ∉ Finset.Icc 1 r := by simp
            rw [hsp, Finset.sum_insert hnm]
            have hstep : k - r + 2 = (k - (r + 1) + 2) + 1 := by omega
            have h2 : 2 ^ (k - r + 2) = 2 ^ (k - (r + 1) + 2) + 2 ^ (k - (r + 1) + 2) := by
              rw [hstep, pow_succ, mul_two]
            have hprev := ihr (by omega)
            omega
        have h1 := htight (m + 1) hm
        rw [hsplit, Finset.sum_insert hnotmem] at h1
        omega
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left A hpow
  by_cases hk : k = 0
  · subst hk; simp
  · have hpos_sum : 0 < (Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) := by
      have hmem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hle := Finset.single_le_sum (f := fun i ↦ A * 2 ^ (k - i + 2)) (fun _ _ ↦ Nat.zero_le _)
        hmem
      have hterm : 0 < A * 2 ^ (k - 1 + 2) := by positivity
      omega
    have hS_le : (Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) ≤ A * 2 ^ (k + 2) :=
      hgeom k le_rfl
    have hreal :
        (((Finset.Icc 1 k).sum (fun i ↦ 2 ^ (i - 1) * f (A * 2 ^ (k - i + 2))) : ℕ) : ℝ) ≤
          (f (A * 2 ^ (k + 2)) : ℝ) := by
      have hrewrite :
          (((Finset.Icc 1 k).sum (fun i ↦ 2 ^ (i - 1) * f (A * 2 ^ (k - i + 2))) : ℕ) : ℝ) =
            (A * 2 ^ (k + 1) : ℝ) * (Finset.Icc 1 k).sum
              (fun i ↦ (f (A * 2 ^ (k - i + 2)) : ℝ) / (A * 2 ^ (k - i + 2) : ℝ)) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
        have hexp : (i - 1) + (k - i + 2) = k + 1 := by omega
        have hden : (A * 2 ^ (k - i + 2) : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hden]
        have hpow_eq : (2 : ℝ) ^ (i - 1) * (2 : ℝ) ^ (k - i + 2) = (2 : ℝ) ^ (k + 1) := by
          rw [← pow_add, hexp]
        nlinarith
      rw [hrewrite]
      have hss := hsuper_sum k
      have hS_ge : (A * 2 ^ (k + 1) : ℝ) ≤
          (((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ) := by
        have hmem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hle := Finset.single_le_sum (f := fun i ↦ A * 2 ^ (k - i + 2))
          (fun _ _ ↦ Nat.zero_le _) hmem
        have h1 : A * 2 ^ (k + 1) ≤ (Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) := by
          have : k + 1 = k - 1 + 2 := by omega
          rwa [this]
        exact_mod_cast h1
      have hfS_le : (f ((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) ≤
          (f (A * 2 ^ (k + 2)) : ℝ) := Nat.cast_le.mpr (hf hS_le)
      have hS_pos_real :
          (0 : ℝ) < (((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr hpos_sum
      calc (A * 2 ^ (k + 1) : ℝ) * (Finset.Icc 1 k).sum
              (fun i ↦ (f (A * 2 ^ (k - i + 2)) : ℝ) / (A * 2 ^ (k - i + 2) : ℝ))
        _ ≤ (A * 2 ^ (k + 1) : ℝ) *
              ((f ((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) /
                (((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hss (by positivity)
        _ ≤ (((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ) *
              ((f ((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) /
                (((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2)) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_ge (by positivity)
        _ = (f ((Finset.Icc 1 k).sum (fun i ↦ A * 2 ^ (k - i + 2))) : ℝ) :=
          mul_div_cancel₀ _ hS_pos_real.ne'
        _ ≤ (f (A * 2 ^ (k + 2)) : ℝ) := hfS_le
    exact_mod_cast hreal

/-- **General superadditive-closure dyadic bound**: for any $f : \mathbb{N} \to \mathbb{N}$ with
$f(0) = 0$ and any $A, k \in \mathbb{N}$,
$$\sum_{i=1}^k 2^{i-1} f(A \cdot 2^{k - i + 2}) \le k \cdot \overline{f}(A \cdot 2^{k + 1}).$$ -/
theorem dyadicSum_le_superadditiveClosure_mul {f : ℕ → ℕ} (hf0 : f 0 = 0) (A k : ℕ) :
    (Finset.Icc 1 k).sum (fun i ↦ 2 ^ (i - 1) * f (A * 2 ^ (k - i + 2))) ≤
      k * superadditiveClosure f (A * 2 ^ (k + 1)) := by
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      2 ^ (i - 1) * f (A * 2 ^ (k - i + 2)) ≤ superadditiveClosure f (A * 2 ^ (k + 1)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hexp : 2 ^ (i - 1) * (A * 2 ^ (k - i + 2)) = A * 2 ^ (k + 1) := by
      calc 2 ^ (i - 1) * (A * 2 ^ (k - i + 2))
        _ = A * (2 ^ (i - 1) * 2 ^ (k - i + 2)) := by ring
        _ = A * 2 ^ ((i - 1) + (k - i + 2)) := by rw [← pow_add]
        _ = A * 2 ^ (k + 1) := by congr 2; omega
    calc 2 ^ (i - 1) * f (A * 2 ^ (k - i + 2))
      _ ≤ 2 ^ (i - 1) * superadditiveClosure f (A * 2 ^ (k - i + 2)) :=
        Nat.mul_le_mul_left _ (le_superadditiveClosure hf0 _)
      _ ≤ superadditiveClosure f (2 ^ (i - 1) * (A * 2 ^ (k - i + 2))) :=
        superadditiveClosure_mul_le f _ _
      _ = superadditiveClosure f (A * 2 ^ (k + 1)) := by rw [hexp]
  calc (Finset.Icc 1 k).sum (fun i ↦ 2 ^ (i - 1) * f (A * 2 ^ (k - i + 2)))
    _ ≤ (Finset.Icc 1 k).sum (fun _ ↦ superadditiveClosure f (A * 2 ^ (k + 1))) :=
      Finset.sum_le_sum hterm
    _ = k * superadditiveClosure f (A * 2 ^ (k + 1)) := by simp

/-- Discrete logarithmic factor $\lfloor \log_2(n + 2) \rfloor + 1$ (positive and monotone for all
$n \in \mathbb{N}$), asymptotically equivalent to $\lceil \log(n + 2) \rceil$. -/
@[expose]
def natLogFactor (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- Unfolding lemma for `PaperLib.Group.natLogFactor`. -/
lemma natLogFactor_def (n : ℕ) : natLogFactor n = Nat.log 2 (n + 2) + 1 := rfl

/-- `natLogFactor` is monotone. -/
lemma natLogFactor_mono : Monotone natLogFactor := fun _ _ hmn ↦
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hmn 2)) 1

/-- `natLogFactor n` is strictly positive for all `n`. -/
lemma natLogFactor_pos (n : ℕ) : 0 < natLogFactor n := Nat.succ_pos _

/-- If $3 \cdot 2^{k-1} \le n$ for $k \ge 1$, then $k \le \mathrm{natLogFactor}(n)$. -/
lemma le_natLogFactor_of_three_mul_pow_le {k n : ℕ} (hk : 1 ≤ k) (h : 3 * 2 ^ (k - 1) ≤ n) :
    k ≤ natLogFactor n := by
  have h2 : 2 ^ (k - 1) ≤ n + 2 := by
    have : 2 ^ (k - 1) ≤ 3 * 2 ^ (k - 1) := by omega
    omega
  have hlog : k - 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by omega) h2
  rw [natLogFactor_def]; omega

/-- For any $f : \mathbb{N} \to \mathbb{N}$ with $f(0) = 0$, the product
$n \mapsto \overline{f}(n) \cdot \mathrm{natLogFactor}(n)$ is monotone and asymptotically
equivalent to $n \mapsto \overline{f}(n) \cdot \lceil \log(n + 2) \rceil$ (for natural log). -/
theorem asymptoticallyEquivalent_mul_natLogFactor_ceil_log (f : ℕ → ℕ) :
    AsymptoticallyEquivalent
      (fun n ↦ superadditiveClosure f n * natLogFactor n)
      (fun n ↦ superadditiveClosure f n * Nat.ceil (Real.log (n + 2 : ℝ))) := by
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (Real.add_one_le_exp 1)
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hsq
  have hceil_mono : Monotone (fun n : ℕ ↦ superadditiveClosure f n *
      Nat.ceil (Real.log (n + 2 : ℝ))) := fun a b hab ↦
    Nat.mul_le_mul (superadditiveClosure_mono f hab) <|
      Nat.ceil_mono (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2))
  have hnat_mono : Monotone (fun n : ℕ ↦ superadditiveClosure f n * natLogFactor n) :=
    fun a b hab ↦ Nat.mul_le_mul (superadditiveClosure_mono f hab) (natLogFactor_mono hab)
  constructor
  · refine asymptoticallyDominates_of_linear_bound hceil_mono (A := 4) (B := 1) (D := 0)
        (E := 0) (F := 0) fun n ↦ ?_
    simp only [one_mul, add_zero, zero_mul]
    have hpow : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n + 2 : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
    have hlog_ge : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log (n + 2 : ℝ) := by
      calc (Nat.log 2 (n + 2) : ℝ) * Real.log 2
        _ = Real.log ((2 : ℝ) ^ Nat.log 2 (n + 2)) := (Real.log_pow 2 _).symm
        _ ≤ Real.log (n + 2 : ℝ) := Real.log_le_log (by positivity) hpow
    have hceil_ge1 : 1 ≤ Nat.ceil (Real.log (n + 2 : ℝ)) := by
      refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      have hle0 : Real.log (n + 2 : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
      have hpos : (0 : ℝ) < Real.log (n + 2 : ℝ) := Real.log_pos (by norm_cast; omega)
      linarith
    have hnat_le : natLogFactor n ≤ 4 * Nat.ceil (Real.log (n + 2 : ℝ)) := by
      have hceil_real : Real.log (n + 2 : ℝ) ≤ (Nat.ceil (Real.log (n + 2 : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have hlog_le : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * (Nat.ceil (Real.log (n + 2 : ℝ)) : ℝ) := by
        nlinarith
      have hlog_nat : Nat.log 2 (n + 2) ≤ 2 * Nat.ceil (Real.log (n + 2 : ℝ)) := by
        exact_mod_cast hlog_le
      rw [natLogFactor_def]
      omega
    calc superadditiveClosure f n * natLogFactor n
      _ ≤ superadditiveClosure f n * (4 * Nat.ceil (Real.log (n + 2 : ℝ))) :=
        Nat.mul_le_mul_left _ hnat_le
      _ = 4 * (superadditiveClosure f n * Nat.ceil (Real.log (n + 2 : ℝ))) := by ring
  · refine asymptoticallyDominates_of_linear_bound hnat_mono (A := 2) (B := 1) (D := 0)
        (E := 0) (F := 0) fun n ↦ ?_
    simp only [one_mul, add_zero, zero_mul]
    have hlt : (n + 2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
    have hlog_le : Real.log (n + 2 : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℕ) := by
      have h1 : Real.log (n + 2 : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (n + 2) + 1)) :=
        Real.log_le_log (by positivity) hlt.le
      rw [Real.log_pow] at h1
      nlinarith
    have hceil_le : Nat.ceil (Real.log (n + 2 : ℝ)) ≤ natLogFactor n := by
      rw [natLogFactor_def]
      exact Nat.ceil_le.mpr hlog_le
    calc superadditiveClosure f n * Nat.ceil (Real.log (n + 2 : ℝ))
      _ ≤ superadditiveClosure f n * natLogFactor n := Nat.mul_le_mul_left _ hceil_le
      _ ≤ 2 * (superadditiveClosure f n * natLogFactor n) := by omega

end DyadicBounds

end Group

end PaperLib
