module

public import PaperLib.Analysis.Fourier.Uncertainty.DiscreteCantor
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Norm

/-!
# Open Quantum Baker's Maps: Definitions and Spectral Gap Setup

This module introduces the quantized open baker's map (open quantum map) $B_{N,\chi}$ associated
with a base $M \ge 1$, a digit alphabet $\mathcal{A} \subseteq \{0, \dots, M-1\}$, and a smooth
cutoff function $\chi \in C_c^\infty((0, 1); [-1, 1])$, together with the classical open baker's
map $\varkappa_{M,\mathcal{A}}$, the limiting spectral radius, and the spectral gap exponent:

1. **Smooth cutoffs**: `Fourier.IsOpenQuantumCutoff` and the non-degenerate smooth bump witness
   `Fourier.exists_isOpenQuantumCutoff`.
2. **Classical open baker's map**: `Fourier.openBakersMap` on $\mathbb{R}^2$ (returning `none`
   outside $\bigcup_{a \in \mathcal{A}} (a/M, (a+1)/M) \times (0, 1)$).
3. **Quantized open baker's map**: `Fourier.cutoffDiag`, `Fourier.openQuantumBlock`,
   `Fourier.openQuantumBaker`, and the power-of-$M$ reindexing `Fourier.openQuantumMap`.
4. **Spectral radius and spectral gap**: `Fourier.openQuantumSpectralRadius`,
   `Fourier.openQuantumLimsupRadius`, and `Fourier.openQuantumSpectralGap`.

## Main declarations

* `Fourier.IsOpenQuantumCutoff`, `Fourier.exists_isOpenQuantumCutoff`
* `Fourier.openBakersMap`, `Fourier.openBakersMap_apply_of_mem`,
  `Fourier.openBakersMap_eq_none_of_not_mem`
* `Fourier.cutoffDiag`, `Fourier.cutoffDiag_def`, `Fourier.cutoffDiag_apply`
* `Fourier.openQuantumBlock`, `Fourier.openQuantumBlock_def`, `Fourier.openQuantumBlock_apply`,
  `Fourier.openQuantumBlock_prod`
* `Fourier.openQuantumBaker`, `Fourier.openQuantumBaker_def`, `Fourier.openQuantumBaker_apply`
* `Fourier.openQuantumMap`, `Fourier.openQuantumMap_zero`, `Fourier.openQuantumMap_succ`
* `Fourier.openQuantumSpectralRadius`, `Fourier.openQuantumSpectralRadius_def`,
  `Fourier.openQuantumSpectralRadius_nonneg`
* `Fourier.openQuantumLimsupRadius`, `Fourier.openQuantumLimsupRadius_def`
* `Fourier.openQuantumSpectralGap`, `Fourier.openQuantumSpectralGap_def`
-/

public section

namespace Fourier

open scoped BigOperators Matrix

section Cutoff

/-- Smooth compactly supported cutoff function $\chi \in C^\infty(\mathbb{R})$ with
$\mathrm{supp}(\chi) \subseteq (0, 1)$ and $|\chi(t)| \le 1$ everywhere. -/
structure IsOpenQuantumCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n χ
  hasCompactSupport : HasCompactSupport χ
  support_subset : tsupport χ ⊆ Set.Ioo (0 : ℝ) 1
  abs_le_one : ∀ t : ℝ, |χ t| ≤ 1

/-- Non-degenerate existence witness for `Fourier.IsOpenQuantumCutoff` with `χ (1 / 2) = 1`
and `0 ≤ χ t ≤ 1`. -/
theorem exists_isOpenQuantumCutoff :
    ∃ χ : ℝ → ℝ, IsOpenQuantumCutoff χ ∧ χ (1 / 2) = 1 ∧ ∀ t : ℝ, 0 ≤ χ t := by
  obtain ⟨χ, hsupp, hcomp, hsmooth, hrange, hval⟩ :=
    exists_contDiff_tsupport_subset (x := (1 / 2 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (n := ⊤)
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have hmem : ∀ t : ℝ, χ t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ hrange ⟨t, rfl⟩
  refine ⟨χ, ⟨fun n ↦ hsmooth.of_le (WithTop.coe_le_coe.mpr le_top), hcomp, hsupp, fun t ↦ ?_⟩,
    hval,
    fun t ↦ (hmem t).1⟩
  rw [abs_of_nonneg (hmem t).1]
  exact (hmem t).2

end Cutoff

section ClassicalBakersMap

/-- Classical open baker's map $\varkappa_{M,\mathcal{A}} : \mathbb{R}^2 \to \mathbb{R}^2$
defined by $(M x - a, (\xi + a)/M)$ on each strip $(a/M, (a+1)/M) \times (0, 1)$ for
$a \in \mathcal{A}$, and sending all other points out of the system (`none`). -/
@[expose] noncomputable def openBakersMap (M : ℕ) (Ac : Finset (Fin M)) (p : ℝ × ℝ) :
    Option (ℝ × ℝ) :=
  @dite (Option (ℝ × ℝ))
    (∃ a ∈ Ac, p.1 ∈ Set.Ioo ((a.val : ℝ) / (M : ℝ)) (((a.val : ℝ) + 1) / (M : ℝ)) ∧
      p.2 ∈ Set.Ioo (0 : ℝ) 1)
    (Classical.propDecidable _)
    (fun h ↦ let a := Classical.choose h
      some ((M : ℝ) * p.1 - (a.val : ℝ), (p.2 + (a.val : ℝ)) / (M : ℝ)))
    (fun _ ↦ none)

private lemma openBakersMap_unique_digit {M : ℕ} (hM : 1 ≤ M) {a₁ a₂ : Fin M} {x : ℝ}
    (h₁ : x ∈ Set.Ioo ((a₁.val : ℝ) / (M : ℝ)) (((a₁.val : ℝ) + 1) / (M : ℝ)))
    (h₂ : x ∈ Set.Ioo ((a₂.val : ℝ) / (M : ℝ)) (((a₂.val : ℝ) + 1) / (M : ℝ))) :
    a₁ = a₂ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rcases h₁ with ⟨h1l, h1r⟩
  rcases h₂ with ⟨h2l, h2r⟩
  have hlt1 : (a₁.val : ℝ) < (a₂.val : ℝ) + 1 := by
    have : (a₁.val : ℝ) / (M : ℝ) < ((a₂.val : ℝ) + 1) / (M : ℝ) := h1l.trans h2r
    exact (div_lt_div_iff_of_pos_right hMpos).mp this
  have hlt2 : (a₂.val : ℝ) < (a₁.val : ℝ) + 1 := by
    have : (a₂.val : ℝ) / (M : ℝ) < ((a₁.val : ℝ) + 1) / (M : ℝ) := h2l.trans h1r
    exact (div_lt_div_iff_of_pos_right hMpos).mp this
  have hn1 : a₁.val < a₂.val + 1 := by exact_mod_cast hlt1
  have hn2 : a₂.val < a₁.val + 1 := by exact_mod_cast hlt2
  exact Fin.ext (by omega)

/-- Evaluation of `Fourier.openBakersMap` on a point in the strip `(a/M, (a+1)/M) × (0, 1)` for
`a ∈ Ac` when `1 ≤ M`. -/
theorem openBakersMap_apply_of_mem {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)} {a : Fin M}
    (ha : a ∈ Ac) {p : ℝ × ℝ}
    (hx : p.1 ∈ Set.Ioo ((a.val : ℝ) / (M : ℝ)) (((a.val : ℝ) + 1) / (M : ℝ)))
    (hξ : p.2 ∈ Set.Ioo (0 : ℝ) 1) :
    openBakersMap M Ac p =
      some ((M : ℝ) * p.1 - (a.val : ℝ), (p.2 + (a.val : ℝ)) / (M : ℝ)) := by
  have hex : ∃ b ∈ Ac, p.1 ∈ Set.Ioo ((b.val : ℝ) / (M : ℝ)) (((b.val : ℝ) + 1) / (M : ℝ)) ∧
      p.2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨a, ha, hx, hξ⟩
  rw [openBakersMap, dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = a := openBakersMap_unique_digit hM hspec.2.1 hx
  rw [heq]

/-- Outside the active strips, `Fourier.openBakersMap` returns `none`. -/
theorem openBakersMap_eq_none_of_not_mem {M : ℕ} (Ac : Finset (Fin M)) {p : ℝ × ℝ}
    (h : ¬ ∃ a ∈ Ac, p.1 ∈ Set.Ioo ((a.val : ℝ) / (M : ℝ)) (((a.val : ℝ) + 1) / (M : ℝ)) ∧
      p.2 ∈ Set.Ioo (0 : ℝ) 1) :
    openBakersMap M Ac p = none := by
  rw [openBakersMap, dite_eq_right_of_eq_false (eq_false h)]

end ClassicalBakersMap

section OpenQuantumMap

/-- Diagonal cutoff matrix $\chi_L$ of size $L \times L$ with diagonal entries
$\chi(j / L)$. -/
@[expose] noncomputable def cutoffDiag (L : ℕ) (χ : ℝ → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun j : Fin L ↦ (χ ((j.val : ℝ) / (L : ℝ)) : ℂ)

/-- Definitional expansion of `Fourier.cutoffDiag`. -/
theorem cutoffDiag_def (L : ℕ) (χ : ℝ → ℝ) :
    cutoffDiag L χ = Matrix.diagonal fun j : Fin L ↦ (χ ((j.val : ℝ) / (L : ℝ)) : ℂ) := rfl

/-- Entrywise formula for `Fourier.cutoffDiag`. -/
@[simp, grind =]
theorem cutoffDiag_apply (L : ℕ) (χ : ℝ → ℝ) (i j : Fin L) :
    cutoffDiag L χ i j = if i = j then (χ ((i.val : ℝ) / (L : ℝ)) : ℂ) else 0 := by
  simp [cutoffDiag_def, Matrix.diagonal_apply]

/-- Block-diagonal matrix $\mathrm{diag}_{a \in \{0,\dots,M-1\}}
(\mathbf{1}_{\mathcal{A}}(a)\, \chi_L \mathcal{F}_L \chi_L)$ of dimension $M L$. -/
@[expose] noncomputable def openQuantumBlock (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    Matrix (Fin (M * L)) (Fin (M * L)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun (p q : Fin M × Fin L) ↦
      if p.1 = q.1 ∧ p.1 ∈ Ac then
        (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ) p.2 q.2
      else 0)

/-- Definitional expansion of `Fourier.openQuantumBlock`. -/
theorem openQuantumBlock_def (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    openQuantumBlock M Ac χ L =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.of fun (p q : Fin M × Fin L) ↦
          if p.1 = q.1 ∧ p.1 ∈ Ac then
            (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ) p.2 q.2
          else 0) := rfl

/-- Entrywise formula for `Fourier.openQuantumBlock`. -/
@[simp, grind =]
theorem openQuantumBlock_apply (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ)
    (i j : Fin (M * L)) :
    openQuantumBlock M Ac χ L i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
          (finProdFinEquiv.symm i).1 ∈ Ac then
        (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ)
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := rfl

/-- Block-index entrywise formula for `Fourier.openQuantumBlock` at `finProdFinEquiv (a, r)`
and `finProdFinEquiv (a', s)`. -/
theorem openQuantumBlock_prod (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ)
    (a a' : Fin M) (r s : Fin L) :
    openQuantumBlock M Ac χ L (finProdFinEquiv (a, r)) (finProdFinEquiv (a', s)) =
      if a = a' ∧ a ∈ Ac then
        (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ) r s
      else 0 := by
  simp [openQuantumBlock_apply]

/-- Quantized open baker's map $B_{M L, \chi} = \mathcal{F}_{M L}^{-1} D_{M, \mathcal{A}, \chi, L}$
of dimension $M L$. -/
@[expose] noncomputable def openQuantumBaker (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    Matrix (Fin (M * L)) (Fin (M * L)) ℂ :=
  (Matrix.unitaryDFT1D (M * L))ᴴ * openQuantumBlock M Ac χ L

/-- Definitional expansion of `Fourier.openQuantumBaker`. -/
theorem openQuantumBaker_def (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    openQuantumBaker M Ac χ L =
      (Matrix.unitaryDFT1D (M * L))ᴴ * openQuantumBlock M Ac χ L := rfl

/-- Entrywise formula for `Fourier.openQuantumBaker`. -/
theorem openQuantumBaker_apply (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ)
    (i j : Fin (M * L)) :
    openQuantumBaker M Ac χ L i j =
      ∑ r : Fin (M * L), (Matrix.unitaryDFT1D (M * L))ᴴ i r * openQuantumBlock M Ac χ L r j :=
  Matrix.mul_apply

/-- Power-of-$M$ reindexed quantized open baker's map on `Fin (M ^ k)`. -/
@[expose] noncomputable def openQuantumMap (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) :
    (k : ℕ) → Matrix (Fin (M ^ k)) (Fin (M ^ k)) ℂ
  | 0 => 0
  | k + 1 =>
      Matrix.reindex (finCongr (pow_succ' M k).symm) (finCongr (pow_succ' M k).symm)
        (openQuantumBaker M Ac χ (M ^ k))

/-- At `k = 0`, `Fourier.openQuantumMap` is `0`. -/
@[simp]
theorem openQuantumMap_zero (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) :
    openQuantumMap M Ac χ 0 = 0 := rfl

/-- At `k + 1`, `Fourier.openQuantumMap` is the `finCongr` reindexing of `openQuantumBaker` at
block size `M ^ k`. -/
theorem openQuantumMap_succ (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (k : ℕ) :
    openQuantumMap M Ac χ (k + 1) =
      Matrix.reindex (finCongr (pow_succ' M k).symm) (finCongr (pow_succ' M k).symm)
        (openQuantumBaker M Ac χ (M ^ k)) := rfl

end OpenQuantumMap

section SpectralGap

/-- Spectral radius $\max \{|\lambda| : \lambda \in \mathrm{Sp}(B_{M L, \chi})\}$
of the quantized open baker's map. -/
@[expose] noncomputable def openQuantumSpectralRadius (M : ℕ) (Ac : Finset (Fin M))
    (χ : ℝ → ℝ) (L : ℕ) : ℝ := by
  classical
  exact if (spectrum ℂ (openQuantumBaker M Ac χ L)).Nonempty then
    sSup (norm '' spectrum ℂ (openQuantumBaker M Ac χ L))
  else 0

/-- Definitional expansion of `Fourier.openQuantumSpectralRadius`. -/
theorem openQuantumSpectralRadius_def (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    openQuantumSpectralRadius M Ac χ L =
      @ite ℝ (spectrum ℂ (openQuantumBaker M Ac χ L)).Nonempty (Classical.propDecidable _)
        (sSup (norm '' spectrum ℂ (openQuantumBaker M Ac χ L))) 0 := rfl

/-- The spectral radius `Fourier.openQuantumSpectralRadius` is always nonnegative. -/
theorem openQuantumSpectralRadius_nonneg (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    0 ≤ openQuantumSpectralRadius M Ac χ L := by
  classical
  rw [openQuantumSpectralRadius_def]
  split_ifs with hne
  · rcases hne with ⟨_, _⟩
    exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  · exact le_rfl

/-- Asymptotic limiting spectral radius
$\limsup_{m \to \infty} \max \{|\lambda| : \lambda \in \mathrm{Sp}(B_{M^{m+1}, \chi})\}$
along powers of $M$. -/
@[expose] noncomputable def openQuantumLimsupRadius (M : ℕ) (Ac : Finset (Fin M))
    (χ : ℝ → ℝ) : ℝ :=
  Filter.limsup (fun m : ℕ ↦ openQuantumSpectralRadius M Ac χ (M ^ m)) Filter.atTop

/-- Definitional expansion of `Fourier.openQuantumLimsupRadius`. -/
theorem openQuantumLimsupRadius_def (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) :
    openQuantumLimsupRadius M Ac χ =
      Filter.limsup (fun m : ℕ ↦ openQuantumSpectralRadius M Ac χ (M ^ m)) Filter.atTop := rfl

/-- Spectral gap exponent in $[0, \infty]$ of the quantized open baker's map sequence:
$\infty$ if the limiting spectral radius vanishes, and
$\max(0, -\log(\mathrm{limsup\;radius}) / \log M)$ otherwise. -/
@[expose] noncomputable def openQuantumSpectralGap (M : ℕ) (Ac : Finset (Fin M))
    (χ : ℝ → ℝ) : ENNReal :=
  if openQuantumLimsupRadius M Ac χ = 0 then ⊤
  else ENNReal.ofReal (max 0 (-Real.log (openQuantumLimsupRadius M Ac χ) / Real.log (M : ℝ)))

/-- Definitional expansion of `Fourier.openQuantumSpectralGap`. -/
theorem openQuantumSpectralGap_def (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) :
    openQuantumSpectralGap M Ac χ =
      if openQuantumLimsupRadius M Ac χ = 0 then ⊤
      else ENNReal.ofReal
        (max 0 (-Real.log (openQuantumLimsupRadius M Ac χ) / Real.log (M : ℝ))) := rfl

end SpectralGap

end Fourier
