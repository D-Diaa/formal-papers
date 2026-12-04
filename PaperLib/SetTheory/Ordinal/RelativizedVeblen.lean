/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Relativized Veblen Hierarchies and Strongly Critical Ordinals

This module develops the relativized strongly critical gamma function `PaperLib.Ordinal.gammaWith`
enumerating the fixed points of `o ↦ Ordinal.veblenWith f o 0` for an ordinal function
`f : Ordinal → Ordinal`, establishes its normality, strict monotonicity, and fixed-point laws,
introduces Veblen-closed ordinals `PaperLib.Ordinal.IsVeblenWithClosed`, and proves the three-way
equivalence characterizing Veblen-closed ordinals as the fixed points of
`Ordinal.veblenWith f · 0` and as the range of `PaperLib.Ordinal.gammaWith f`
(`PaperLib.Ordinal.isVeblenWithClosed_tfae`), specializing to the Feferman–Schütte function
`Ordinal.gamma`, all unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Ordinal.gammaWith`: relativized strongly critical gamma function
  `Ordinal.deriv (Ordinal.veblenWith f · 0)`.
* `PaperLib.Ordinal.IsVeblenWithClosed`: closure of a positive ordinal $\gamma > 0$ under binary
  `Ordinal.veblenWith f`.

## Main results

* `PaperLib.Ordinal.isNormal_gammaWith`, `PaperLib.Ordinal.strictMono_gammaWith`,
  `PaperLib.Ordinal.mem_range_gammaWith`, `PaperLib.Ordinal.veblenWith_gammaWith_zero`,
  `PaperLib.Ordinal.apply_gammaWith_eq`: normality, strict monotonicity, and fixed-point
  enumeration laws of `PaperLib.Ordinal.gammaWith`.
* `PaperLib.Ordinal.isVeblenWithClosed_iff_veblenWith_zero_eq`,
  `PaperLib.Ordinal.isVeblenWithClosed_iff_mem_range_gammaWith`,
  `PaperLib.Ordinal.isVeblenWithClosed_tfae`: characterization of ordinals closed under
  `Ordinal.veblenWith f`.
* `PaperLib.Ordinal.veblen_lt_gamma`,
  `PaperLib.Ordinal.mem_range_gamma_iff_isVeblenWithClosed`: specialization to the
  Feferman–Schütte gamma hierarchy `Ordinal.gamma`.

## References

* [S. Feferman, *Systems of predicative analysis*][feferman1964], J. Symbolic Logic **29** (1964),
  1--30, doi:10.2307/2269764.
* [K. Schütte, *Proof Theory*][schuette1977], Grundlehren der mathematischen Wissenschaften
  **225**, Springer-Verlag, Berlin, 1977, doi:10.1007/978-3-642-66473-1.
* [W. Pohlers, *Proof Theory: The First Step into Impredicativity*][pohlers2008], Universitext,
  Springer, Berlin, 2008, doi:10.1007/978-3-540-69319-2.

## Tags

ordinal, Veblen hierarchy, gamma function, strongly critical ordinal, fixed point
-/

public section

universe u

namespace PaperLib.Ordinal

open Order Set
open _root_.Ordinal

section RelativizedVeblenHierarchy

variable {f : _root_.Ordinal.{u} → _root_.Ordinal.{u}}
variable {o o₁ o₂ γ a b : _root_.Ordinal.{u}}

/-! ### Relativized Strongly Critical Gamma Function -/

/-- The relativized strongly critical gamma function `PaperLib.Ordinal.gammaWith f` associated to
an ordinal function `f : Ordinal → Ordinal`, defined as the derivative
`Ordinal.deriv (Ordinal.veblenWith f · 0)` enumerating the fixed points of
`o ↦ Ordinal.veblenWith f o 0`. -/
@[expose]
noncomputable def gammaWith (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    _root_.Ordinal.{u} → _root_.Ordinal.{u} :=
  deriv (veblenWith f · 0)

/-- Definitional unfolding of `PaperLib.Ordinal.gammaWith`. -/
lemma gammaWith_def (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    gammaWith f = deriv (veblenWith f · 0) :=
  rfl

/-- When specialized to the base-$\omega$ exponential $f(\alpha) = \omega^\alpha$,
`PaperLib.Ordinal.gammaWith` coincides with the Feferman–Schütte gamma function `Ordinal.gamma`.
-/
@[simp, grind =]
theorem gammaWith_opow_eq_gamma :
    gammaWith (ω ^ · : _root_.Ordinal.{u} → _root_.Ordinal.{u}) = gamma :=
  rfl

/-- For any function `f : Ordinal → Ordinal`, `PaperLib.Ordinal.gammaWith f` is a normal ordinal
function. -/
theorem isNormal_gammaWith (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    IsNormal (gammaWith f) :=
  isNormal_deriv _

/-- For any function `f : Ordinal → Ordinal`, `PaperLib.Ordinal.gammaWith f` is strictly
monotone. -/
theorem strictMono_gammaWith (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    StrictMono (gammaWith f) :=
  (isNormal_gammaWith f).strictMono

/-- For any function `f : Ordinal → Ordinal`, `PaperLib.Ordinal.gammaWith f` is monotone. -/
theorem monotone_gammaWith (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    Monotone (gammaWith f) :=
  (isNormal_gammaWith f).monotone

/-- Every ordinal $o$ is bounded above by `PaperLib.Ordinal.gammaWith f o`. -/
theorem le_gammaWith_self (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) (o : _root_.Ordinal.{u}) :
    o ≤ gammaWith f o :=
  (strictMono_gammaWith f).id_le o

/-- Strict inequality invariance for `PaperLib.Ordinal.gammaWith f`. -/
@[simp, grind =]
theorem gammaWith_lt_gammaWith : gammaWith f o₁ < gammaWith f o₂ ↔ o₁ < o₂ :=
  (strictMono_gammaWith f).lt_iff_lt

/-- Weak inequality invariance for `PaperLib.Ordinal.gammaWith f`. -/
@[simp, grind =]
theorem gammaWith_le_gammaWith : gammaWith f o₁ ≤ gammaWith f o₂ ↔ o₁ ≤ o₂ :=
  (strictMono_gammaWith f).le_iff_le

/-- Strict monotonicity of `PaperLib.Ordinal.gammaWith f` for `gcongr`. -/
@[gcongr]
theorem gammaWith_lt_gammaWith_of_lt (h : o₁ < o₂) :
    gammaWith f o₁ < gammaWith f o₂ :=
  strictMono_gammaWith f h

/-- Monotonicity of `PaperLib.Ordinal.gammaWith f` for `gcongr`. -/
@[gcongr]
theorem gammaWith_le_gammaWith_of_le (h : o₁ ≤ o₂) :
    gammaWith f o₁ ≤ gammaWith f o₂ :=
  monotone_gammaWith f h

/-- Injectivity equivalence for `PaperLib.Ordinal.gammaWith f`. -/
@[simp, grind =]
theorem gammaWith_inj : gammaWith f o₁ = gammaWith f o₂ ↔ o₁ = o₂ :=
  (strictMono_gammaWith f).injective.eq_iff

/-- Characterization of the range of `PaperLib.Ordinal.gammaWith f` for a normal function `f` with
`0 < f 0`: an ordinal `o` belongs to `Set.range (gammaWith f)` if and only if
`Ordinal.veblenWith f o 0 = o`. -/
theorem mem_range_gammaWith (hf : IsNormal f) (hp : 0 < f 0) :
    o ∈ range (gammaWith f) ↔ veblenWith f o 0 = o :=
  mem_range_deriv (isNormal_veblenWith_zero hf hp)

/-- Every value `PaperLib.Ordinal.gammaWith f o` is a fixed point of
`Ordinal.veblenWith f · 0`. -/
@[simp, grind =]
theorem veblenWith_gammaWith_zero (hf : IsNormal f) (hp : 0 < f 0) (o : _root_.Ordinal.{u}) :
    veblenWith f (gammaWith f o) 0 = gammaWith f o :=
  deriv_fp (isNormal_veblenWith_zero hf hp) o

/-- The initial relativized strongly critical ordinal `PaperLib.Ordinal.gammaWith f 0` equals the
least fixed point `Ordinal.nfp (Ordinal.veblenWith f · 0) 0`. -/
theorem gammaWith_zero_eq_nfp (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    gammaWith f 0 = nfp (veblenWith f · 0) 0 :=
  deriv_zero_right _

/-- Successor step of `PaperLib.Ordinal.gammaWith f`: `gammaWith f (o + 1)` is the next fixed
point of `Ordinal.veblenWith f · 0` above `gammaWith f o`. -/
theorem gammaWith_add_one_eq_nfp (f : _root_.Ordinal.{u} → _root_.Ordinal.{u})
    (o : _root_.Ordinal.{u}) :
    gammaWith f (o + 1) = nfp (veblenWith f · 0) (gammaWith f o + 1) := by
  rw [gammaWith_def, deriv_add_one]

/-- Limit continuity of `PaperLib.Ordinal.gammaWith f`: at any successor-limit ordinal `o`,
`gammaWith f o` is the supremum of `gammaWith f a` over `a < o`. -/
theorem gammaWith_of_isSuccLimit (f : _root_.Ordinal.{u} → _root_.Ordinal.{u})
    {o : _root_.Ordinal.{u}} (ho : IsSuccLimit o) :
    gammaWith f o = ⨆ a : Set.Iio o, gammaWith f a.1 :=
  (isNormal_gammaWith f).apply_of_isSuccLimit ho

/-- Minimality of `PaperLib.Ordinal.gammaWith f 0` among pre-fixed points of
`Ordinal.veblenWith f · 0`. -/
theorem gammaWith_zero_le_of_veblenWith_le (hf : IsNormal f) (h : veblenWith f o 0 ≤ o) :
    gammaWith f 0 ≤ o := by
  rw [gammaWith_zero_eq_nfp]
  exact nfp_le_fp (veblenWith_left_monotone hf 0) zero_le h

/-- Every value `PaperLib.Ordinal.gammaWith f o` is strictly positive when `f` is normal with
`0 < f 0`. -/
theorem gammaWith_pos (hf : IsNormal f) (hp : 0 < f 0) (o : _root_.Ordinal.{u}) :
    0 < gammaWith f o := by
  rw [← veblenWith_gammaWith_zero hf hp o]
  exact veblenWith_pos hf hp

/-- Every value `PaperLib.Ordinal.gammaWith f o` is nonzero when `f` is normal with
`0 < f 0`. -/
theorem gammaWith_ne_zero (hf : IsNormal f) (hp : 0 < f 0) (o : _root_.Ordinal.{u}) :
    gammaWith f o ≠ 0 :=
  (gammaWith_pos hf hp o).ne'

/-- Every value `PaperLib.Ordinal.gammaWith f o` is a fixed point of the base normal function
`f`. -/
theorem apply_gammaWith_eq (hf : IsNormal f) (hp : 0 < f 0) (o : _root_.Ordinal.{u}) :
    f (gammaWith f o) = gammaWith f o := by
  have hpos : 0 < gammaWith f o := gammaWith_pos hf hp o
  have hfp := veblenWith_veblenWith_of_lt hf hpos 0
  rwa [veblenWith_zero, veblenWith_gammaWith_zero hf hp o] at hfp

/-! ### Veblen Closure and Three-Way Characterization -/

/-- An ordinal $\gamma$ is closed under the relativized Veblen hierarchy `Ordinal.veblenWith f` if
$0 < \gamma$ and `veblenWith f a b < γ` for all $a < \gamma$ and $b < \gamma$. -/
@[expose]
def IsVeblenWithClosed (f : _root_.Ordinal.{u} → _root_.Ordinal.{u})
    (γ : _root_.Ordinal.{u}) : Prop :=
  0 < γ ∧ ∀ a < γ, ∀ b < γ, veblenWith f a b < γ

/-- Definitional unfolding of `PaperLib.Ordinal.IsVeblenWithClosed`. -/
lemma isVeblenWithClosed_def (f : _root_.Ordinal.{u} → _root_.Ordinal.{u})
    (γ : _root_.Ordinal.{u}) :
    IsVeblenWithClosed f γ = (0 < γ ∧ ∀ a < γ, ∀ b < γ, veblenWith f a b < γ) :=
  rfl

/-- Characterization of `PaperLib.Ordinal.IsVeblenWithClosed` by positivity and binary
closure. -/
theorem isVeblenWithClosed_iff (f : _root_.Ordinal.{u} → _root_.Ordinal.{u})
    (γ : _root_.Ordinal.{u}) :
    IsVeblenWithClosed f γ ↔ 0 < γ ∧ ∀ a < γ, ∀ b < γ, veblenWith f a b < γ :=
  Iff.rfl

/-- Every ordinal satisfying `PaperLib.Ordinal.IsVeblenWithClosed f γ` is strictly positive. -/
theorem IsVeblenWithClosed.pos (hγ : IsVeblenWithClosed f γ) : 0 < γ :=
  hγ.1

/-- Binary closure under `Ordinal.veblenWith f` below a Veblen-closed ordinal $\gamma$. -/
theorem IsVeblenWithClosed.veblenWith_lt (hγ : IsVeblenWithClosed f γ)
    (ha : a < γ) (hb : b < γ) : veblenWith f a b < γ :=
  hγ.2 a ha b hb

/-- If $\gamma$ is a fixed point of `Ordinal.veblenWith f · 0`, then $\gamma$ is closed under
`(a, b) ↦ Ordinal.veblenWith f a b` for all $a < \gamma$ and $b < \gamma$. -/
theorem veblenWith_lt_of_veblenWith_zero_eq (hf : IsNormal f) (hγ : veblenWith f γ 0 = γ)
    (ha : a < γ) (hb : b < γ) : veblenWith f a b < γ := by
  conv_rhs => rw [← hγ]
  exact (veblenWith_lt_veblenWith_iff hf).mpr (Or.inr (Or.inl ⟨ha, by rwa [hγ]⟩))

/-- Conversely, if $\gamma$ is closed under `Ordinal.veblenWith f`
(`PaperLib.Ordinal.IsVeblenWithClosed`) for a normal function `f` with `0 < f 0`, then
`Ordinal.veblenWith f γ 0 = γ`. -/
theorem veblenWith_zero_eq_of_isVeblenWithClosed (hf : IsNormal f) (hp : 0 < f 0)
    (hγ : IsVeblenWithClosed f γ) : veblenWith f γ 0 = γ := by
  apply le_antisymm _ (left_le_veblenWith hf hp γ 0)
  have h00 : veblenWith f 0 0 < γ := hγ.veblenWith_lt hγ.pos hγ.pos
  have hpos : 0 < veblenWith f 0 0 := veblenWith_pos hf hp
  have hlim : IsSuccLimit γ := by
    refine ⟨not_isMin_iff.mpr ⟨0, hγ.pos⟩, fun b hb ↦ ?_⟩
    have hbc : b < veblenWith f b (veblenWith f 0 0) :=
      (left_le_veblenWith hf hp b 0).trans_lt ((veblenWith_lt_veblenWith_iff_right hf).mpr hpos)
    exact hb.2 hbc (hγ.veblenWith_lt hb.lt h00)
  exact ((isNormal_veblenWith_zero hf hp).le_iff_forall_le hlim).mpr
    (fun a ha ↦ (hγ.veblenWith_lt ha hγ.pos).le)

/-- For any normal function `f` with `0 < f 0`, an ordinal $\gamma$ satisfies
`PaperLib.Ordinal.IsVeblenWithClosed f γ` if and only if `Ordinal.veblenWith f γ 0 = γ`. -/
theorem isVeblenWithClosed_iff_veblenWith_zero_eq (hf : IsNormal f) (hp : 0 < f 0) :
    IsVeblenWithClosed f γ ↔ veblenWith f γ 0 = γ :=
  ⟨veblenWith_zero_eq_of_isVeblenWithClosed hf hp,
   fun h ↦ ⟨by rw [← h]; exact veblenWith_pos hf hp,
     fun _ ha _ hb ↦ veblenWith_lt_of_veblenWith_zero_eq hf h ha hb⟩⟩

/-- For any normal function `f` with `0 < f 0`, an ordinal $\gamma$ satisfies
`PaperLib.Ordinal.IsVeblenWithClosed f γ` if and only if $\gamma$ belongs to the range of
`PaperLib.Ordinal.gammaWith f`. -/
theorem isVeblenWithClosed_iff_mem_range_gammaWith (hf : IsNormal f) (hp : 0 < f 0) :
    IsVeblenWithClosed f γ ↔ γ ∈ range (gammaWith f) := by
  rw [isVeblenWithClosed_iff_veblenWith_zero_eq hf hp, mem_range_gammaWith hf hp]

/-- Three-way characterization of strongly critical ordinals for a normal function `f` with
`0 < f 0`: closure under `Ordinal.veblenWith f`, fixed-point invariance
`Ordinal.veblenWith f γ 0 = γ`, and membership in `Set.range (PaperLib.Ordinal.gammaWith f)` are
equivalent. -/
theorem isVeblenWithClosed_tfae (hf : IsNormal f) (hp : 0 < f 0) (γ : _root_.Ordinal.{u}) :
    [IsVeblenWithClosed f γ, veblenWith f γ 0 = γ, γ ∈ range (gammaWith f)].TFAE := by
  tfae_have 1 ↔ 2 := isVeblenWithClosed_iff_veblenWith_zero_eq hf hp
  tfae_have 2 ↔ 3 := (mem_range_gammaWith hf hp).symm
  tfae_finish

/-- Every value `PaperLib.Ordinal.gammaWith f o` is closed under `Ordinal.veblenWith f`. -/
theorem isVeblenWithClosed_gammaWith (hf : IsNormal f) (hp : 0 < f 0)
    (o : _root_.Ordinal.{u}) :
    IsVeblenWithClosed f (gammaWith f o) :=
  (isVeblenWithClosed_iff_mem_range_gammaWith hf hp).mpr ⟨o, rfl⟩

/-- Specialization to the standard Veblen hierarchy: for all $a < \Gamma_o$ and $b < \Gamma_o$,
`Ordinal.veblen a b < Ordinal.gamma o`. -/
theorem veblen_lt_gamma (ha : a < gamma o) (hb : b < gamma o) : veblen a b < gamma o :=
  veblenWith_lt_of_veblenWith_zero_eq (isNormal_opow one_lt_omega0) (veblen_gamma_zero o) ha hb

/-- An ordinal $\gamma$ belongs to the range of the Feferman–Schütte function `Ordinal.gamma` if
and only if $\gamma$ is closed under the Veblen hierarchy
(`PaperLib.Ordinal.IsVeblenWithClosed (ω ^ ·) γ`). -/
theorem mem_range_gamma_iff_isVeblenWithClosed :
    γ ∈ range gamma ↔ IsVeblenWithClosed (ω ^ ·) γ :=
  (isVeblenWithClosed_iff_mem_range_gammaWith
    (isNormal_opow one_lt_omega0) (by rw [opow_zero]; exact zero_lt_one)).symm

/-- Every Feferman–Schütte strongly critical ordinal `Ordinal.gamma o` is closed under the Veblen
hierarchy. -/
theorem isVeblenWithClosed_gamma (o : _root_.Ordinal.{u}) :
    IsVeblenWithClosed (ω ^ ·) (gamma o) :=
  isVeblenWithClosed_gammaWith
    (isNormal_opow one_lt_omega0) (by rw [opow_zero]; exact zero_lt_one) o

/-- The ordinal $0$ is not closed under `Ordinal.veblenWith f` for any `f`. -/
theorem not_isVeblenWithClosed_zero (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    ¬ IsVeblenWithClosed f 0 :=
  fun h ↦ lt_irrefl 0 h.pos

/-- The positive ordinal $1$ is not closed under the standard Veblen hierarchy, since
$\varphi(0, 0) = \omega^0 = 1 \not< 1$. -/
theorem not_isVeblenWithClosed_one :
    ¬ IsVeblenWithClosed (ω ^ · : _root_.Ordinal.{u} → _root_.Ordinal.{u}) 1 := by
  intro h
  have hlt := h.veblenWith_lt zero_lt_one zero_lt_one
  rw [veblenWith_zero, opow_zero] at hlt
  exact lt_irrefl 1 hlt

/-- The first epsilon number $\varepsilon_0$ is closed under $x \mapsto \omega^x$ yet is not closed
under the binary Veblen hierarchy, since $1 < \varepsilon_0$ and $\varphi(1, 0) =
\varepsilon_0$. -/
theorem not_isVeblenWithClosed_epsilon_zero :
    ¬ IsVeblenWithClosed (ω ^ · : _root_.Ordinal.{u} → _root_.Ordinal.{u}) (epsilon.{u} 0) := by
  intro h
  have h1 : ((1 : ℕ) : _root_.Ordinal.{u}) < epsilon.{u} 0 := natCast_lt_epsilon 1 0
  rw [Nat.cast_one] at h1
  have hlt : veblen 1 0 < epsilon.{u} 0 := h.veblenWith_lt h1 (epsilon_pos 0)
  exact lt_irrefl (epsilon.{u} 0) hlt

/-- For every normal function `f` with `0 < f 0`, there exists an ordinal closed under
`Ordinal.veblenWith f`. -/
theorem exists_isVeblenWithClosed (hf : IsNormal f) (hp : 0 < f 0) :
    ∃ γ : _root_.Ordinal.{u}, IsVeblenWithClosed f γ :=
  ⟨gammaWith f 0, isVeblenWithClosed_gammaWith hf hp 0⟩

/-- `PaperLib.Ordinal.IsVeblenWithClosed` is non-tautological on positive ordinals:
$\varepsilon_0 > 0$ is not closed under the binary Veblen hierarchy. -/
theorem exists_not_isVeblenWithClosed :
    ∃ γ : _root_.Ordinal.{u}, 0 < γ ∧ ¬ IsVeblenWithClosed (ω ^ ·) γ :=
  ⟨epsilon.{u} 0, epsilon_pos 0, not_isVeblenWithClosed_epsilon_zero⟩

end RelativizedVeblenHierarchy

end PaperLib.Ordinal
