module

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

import PaperLib.Geometry.Diffeomorphism.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Smooth Dynamical Conjugacy, Tangential Isotropy, and Multiplier Rigidity

This module develops smooth dynamical conjugacies by $C^n$ diffeomorphisms, the tangential isotropy
representation of point stabilizers $\mathrm{Stab}_{\mathrm{Diff}^n(M)}(x_0)$ on the tangent space
$T_{x_0} M$, linear similarity of periodic-point return differentials together with their
determinant, spectral, and trace invariants, and the explicit separation between topological
conjugacy and $C^1$ conjugacy for hyperbolic linear dilations on $\mathbb{R}$.

## Main declarations

- `Diffeomorph.IsSmoothConjugacy`, `Dynamics.IsSmoothlyConjugate`,
  `Dynamics.equivalence_isSmoothlyConjugate`: $C^n$ smooth dynamical conjugacies and smooth
  conjugacy equivalence of discrete-time self-maps on charted manifolds.
- `Diffeomorph.IsSmoothConjugacy.isTopologicalConjugacy`,
  `Dynamics.IsSmoothlyConjugate.isTopologicallyConjugate`,
  `Diffeomorph.isSmoothConjugacy_iff_diffCongr_eq`, `Diffeomorph.IsSmoothConjugacy.zpow`:
  bridge to `Homeomorph.IsTopologicalConjugacy` (inheriting period, fixed-point, periodic-point, and
  $\omega$-limit invariants), group-conjugation characterization via `Diffeomorph.diffCongr`, and
  integer-iterate permanence.
- `Diffeomorph.tangentReturnEquiv`, `Diffeomorph.isotropyTangentHom`: the period-return tangent
  automorphism $(df)_{x_0} \in \mathrm{Aut}_{\mathbb{K}}^{\mathrm{cont}}(T_{x_0} M)$ at a fixed
  point $f(x_0) = x_0$ ($n \ne 0$) and the bundled tangential isotropy homomorphism on
  `MulAction.stabilizer (M ≃ₘ^n⟮I, I⟯ M) x₀`.
- `Diffeomorph.IsSmoothConjugacy.tangentReturnEquiv_comp_mfderiv`,
  `Diffeomorph.IsSmoothConjugacy.tangentReturnEquiv_pow_eq`: periodic-point return differential
  intertwining and linear similarity under $C^n$ ($n \ne 0$) conjugacy.
- `Diffeomorph.IsSmoothConjugacy.det_tangentReturnEquiv_eq_of_isSmoothConjugacy`,
  `Diffeomorph.IsSmoothConjugacy.spectrum_tangentReturnEquiv_eq_of_isSmoothConjugacy`,
  `Diffeomorph.IsSmoothConjugacy.spectrum_clm_tangentReturnEquiv_eq_of_isSmoothConjugacy`,
  `Diffeomorph.IsSmoothConjugacy.trace_tangentReturnEquiv_eq_of_isSmoothConjugacy`,
  `Diffeomorph.IsSmoothConjugacy.deriv_pow_eq_real`: determinant, linear and continuous-operator
  spectrum, finite-dimensional trace, and one-dimensional multiplier invariants of smooth conjugacy.
- `Diffeomorph.realDilationTwo`, `Diffeomorph.realDilationThree`,
  `Homeomorph.oddRpowHomeomorph`, `Dynamics.isTopologicallyConjugate_realDilationTwo_three`,
  `Dynamics.not_isSmoothlyConjugate_realDilationTwo_three`: smooth linear dilations $x \mapsto 2x$
  and $x \mapsto 3x$ on $\mathbb{R}$, the explicit odd power homeomorphism $\psi_\alpha$, and the
  separation between topological conjugacy and $C^n$ ($n \ne 0$) smooth conjugacy.
-/

@[expose] public section

open Function Set
open scoped ContDiff Manifold

section SmoothConjugacy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {m n : ℕ∞ω}

namespace Diffeomorph

/-- A $C^n$ diffeomorphism $h : M \simeq_m^n(I, J) N$ is a smooth dynamical conjugacy from
$f : M \to M$ to $g : N \to N$ if $h(f(x)) = g(h(x))$ for every $x \in M$. -/
def IsSmoothConjugacy (h : M ≃ₘ^n⟮I, J⟯ N) (f : M → M) (g : N → N) : Prop :=
  Semiconj h f g

/-- Definitional unfolding of `Diffeomorph.IsSmoothConjugacy` as `Function.Semiconj`. -/
lemma isSmoothConjugacy_def (h : M ≃ₘ^n⟮I, J⟯ N) (f : M → M) (g : N → N) :
    h.IsSmoothConjugacy f g = Semiconj h f g := rfl

/-- Characterization of `Diffeomorph.IsSmoothConjugacy` via `Function.Semiconj`. -/
@[simp, grind =]
lemma isSmoothConjugacy_iff {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N} :
    h.IsSmoothConjugacy f g ↔ Semiconj h f g := Iff.rfl

/-- Extract the underlying `Function.Semiconj` relation from `Diffeomorph.IsSmoothConjugacy`. -/
lemma IsSmoothConjugacy.semiconj {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) : Semiconj h f g := hh

/-- Pointwise intertwining equation $h(f(x)) = g(h(x))$ of a smooth dynamical conjugacy. -/
lemma IsSmoothConjugacy.eq {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) (x : M) : h (f x) = g (h x) := hh x

/-- Functional composition characterization `⇑h ∘ f = g ∘ ⇑h` of `Diffeomorph.IsSmoothConjugacy`. -/
lemma isSmoothConjugacy_iff_comp_eq {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N} :
    h.IsSmoothConjugacy f g ↔ ⇑h ∘ f = g ∘ ⇑h := by
  rw [isSmoothConjugacy_iff]
  exact ⟨Semiconj.comp_eq, fun hc x ↦ congrFun hc x⟩

/-- Inverse-conjugation characterization `g = ⇑h ∘ f ∘ ⇑h.symm` of
`Diffeomorph.IsSmoothConjugacy`. -/
lemma isSmoothConjugacy_iff_eq_comp_symm {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N} :
    h.IsSmoothConjugacy f g ↔ g = ⇑h ∘ f ∘ ⇑h.symm :=
  Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := h.toHomeomorph)

/-- The identity $C^n$ diffeomorphism `Diffeomorph.refl I M n` smoothly conjugates any self-map
$f : M \to M$ to itself. -/
lemma IsSmoothConjugacy.refl (f : M → M) :
    (Diffeomorph.refl I M n).IsSmoothConjugacy f f := Semiconj.id_left

/-- Symmetry of smooth dynamical conjugacy: if $h$ smoothly conjugates $f$ to $g$, then $h^{-1}$
smoothly conjugates $g$ to $f$. -/
lemma IsSmoothConjugacy.symm {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) :
    h.symm.IsSmoothConjugacy g f :=
  Homeomorph.IsTopologicalConjugacy.symm (h := h.toHomeomorph) hh

/-- Composition of smooth dynamical conjugacies: if $h_1$ conjugates $f$ to $g$ and $h_2$
conjugates $g$ to $k$, then `h₁.trans h₂` conjugates $f$ to $k$. -/
lemma IsSmoothConjugacy.trans {h₁ : M ≃ₘ^n⟮I, J⟯ N} {h₂ : N ≃ₘ^n⟮J, K⟯ P}
    {f : M → M} {g : N → N} {k : P → P}
    (hh₁ : h₁.IsSmoothConjugacy f g) (hh₂ : h₂.IsSmoothConjugacy g k) :
    (h₁.trans h₂).IsSmoothConjugacy f k := hh₂.comp_left hh₁

/-- Every $C^n$ smooth conjugacy $h$ induces a topological conjugacy `h.toHomeomorph`. -/
lemma IsSmoothConjugacy.isTopologicalConjugacy {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) :
    h.toHomeomorph.IsTopologicalConjugacy f g := hh

/-- Smooth conjugacies preserve forward iterates $f^{[k]}$ and $g^{[k]}$. -/
lemma IsSmoothConjugacy.iterate {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) (k : ℕ) :
    h.IsSmoothConjugacy (f^[k]) (g^[k]) := hh.iterate_right k

/-- Unconditional minimal-period invariance $\mathrm{per}_g(h(x)) = \mathrm{per}_f(x)$ under a
$C^n$ smooth conjugacy. -/
theorem IsSmoothConjugacy.minimalPeriod_eq {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) (x : M) :
    minimalPeriod g (h x) = minimalPeriod f x :=
  hh.isTopologicalConjugacy.minimalPeriod_eq x

/-- Exact preservation $h(\mathrm{Fix}(f)) = \mathrm{Fix}(g)$ of fixed-point sets under a $C^n$
smooth conjugacy. -/
theorem IsSmoothConjugacy.image_fixedPoints {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) :
    h '' fixedPoints f = fixedPoints g :=
  hh.isTopologicalConjugacy.image_fixedPoints

/-- Exact preservation $h(\mathrm{Per}_k(f)) = \mathrm{Per}_k(g)$ of period-$k$ points under a
$C^n$ smooth conjugacy. -/
theorem IsSmoothConjugacy.image_ptsOfPeriod {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) (k : ℕ) :
    h '' ptsOfPeriod f k = ptsOfPeriod g k :=
  hh.isTopologicalConjugacy.image_ptsOfPeriod k

/-- Exact preservation $h(\mathrm{Per}(f)) = \mathrm{Per}(g)$ of periodic points under a $C^n$
smooth conjugacy. -/
theorem IsSmoothConjugacy.image_periodicPts {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) :
    h '' periodicPts f = periodicPts g :=
  hh.isTopologicalConjugacy.image_periodicPts

/-- Exact preservation $h(\omega_f(x)) = \omega_g(h(x))$ of discrete $\omega$-limit sets under a
$C^n$ smooth conjugacy. -/
theorem IsSmoothConjugacy.image_discreteOmegaLimit {h : M ≃ₘ^n⟮I, J⟯ N} {f : M → M} {g : N → N}
    (hh : h.IsSmoothConjugacy f g) (x : M) :
    h '' Dynamics.discreteOmegaLimit f x = Dynamics.discreteOmegaLimit g (h x) :=
  hh.isTopologicalConjugacy.image_discreteOmegaLimit x

/-- Group-conjugation characterization on self-diffeomorphism groups: for
$f \in \mathrm{Diff}^n(M)$ and $g \in \mathrm{Diff}^n(N)$, a diffeomorphism
$h \in \mathrm{Diff}^n(M, N)$ smoothly conjugates $f$ to $g$ if and only if
`Diffeomorph.diffCongr h f = g`. -/
theorem isSmoothConjugacy_iff_diffCongr_eq {h : M ≃ₘ^n⟮I, J⟯ N}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N} :
    h.IsSmoothConjugacy f g ↔ diffCongr h f = g := by
  rw [isSmoothConjugacy_iff_eq_comp_symm, Diffeomorph.ext_iff]
  refine ⟨fun hg y ↦ ?_, fun hg ↦ funext fun y ↦ ?_⟩
  · rw [diffCongr_apply_apply, hg]; rfl
  · rw [← hg y, diffCongr_apply_apply]; rfl

/-- If $h$ smoothly conjugates $f \in \mathrm{Diff}^n(M)$ to $g \in \mathrm{Diff}^n(N)$, then $h$
smoothly conjugates every integer power $f^k$ to $g^k$ ($k \in \mathbb{Z}$). -/
theorem IsSmoothConjugacy.zpow {h : M ≃ₘ^n⟮I, J⟯ N}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (k : ℤ) :
    h.IsSmoothConjugacy ⇑(f ^ k) ⇑(g ^ k) :=
  hh.semiconj.diffeomorph_zpow_right k

/-- If $h$ smoothly conjugates $f \in \mathrm{Diff}^n(M)$ to $g \in \mathrm{Diff}^n(N)$, then $h$
smoothly conjugates every natural power $f^k$ to $g^k$ ($k \in \mathbb{N}$). -/
theorem IsSmoothConjugacy.pow {h : M ≃ₘ^n⟮I, J⟯ N}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (k : ℕ) :
    h.IsSmoothConjugacy ⇑(f ^ k) ⇑(g ^ k) := by
  simpa only [zpow_natCast] using hh.zpow (k : ℤ)

end Diffeomorph

namespace Dynamics

/-- Two discrete-time self-maps $f : M \to M$ and $g : N \to N$ on charted manifolds modelled on
$I$ and $J$ are $C^n$-smoothly conjugate if there exists a $C^n$ diffeomorphism
$h : M \simeq_m^n(I, J) N$ satisfying `h.IsSmoothConjugacy f g`. -/
def IsSmoothlyConjugate (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
    (n : ℕ∞ω) (f : M → M) (g : N → N) : Prop :=
  ∃ h : M ≃ₘ^n⟮I, J⟯ N, h.IsSmoothConjugacy f g

/-- Definitional unfolding of `Dynamics.IsSmoothlyConjugate`. -/
lemma isSmoothlyConjugate_def (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
    (n : ℕ∞ω) (f : M → M) (g : N → N) :
    IsSmoothlyConjugate I J n f g = ∃ h : M ≃ₘ^n⟮I, J⟯ N, h.IsSmoothConjugacy f g := rfl

/-- Existential characterization of `Dynamics.IsSmoothlyConjugate`. -/
@[simp, grind =]
lemma isSmoothlyConjugate_iff {f : M → M} {g : N → N} :
    IsSmoothlyConjugate I J n f g ↔ ∃ h : M ≃ₘ^n⟮I, J⟯ N, h.IsSmoothConjugacy f g := Iff.rfl

/-- Reflexivity of $C^n$ smooth conjugacy on $M$. -/
@[refl]
lemma IsSmoothlyConjugate.refl (f : M → M) : IsSmoothlyConjugate I I n f f :=
  ⟨Diffeomorph.refl I M n, Diffeomorph.IsSmoothConjugacy.refl f⟩

/-- Symmetry of $C^n$ smooth conjugacy between charted manifolds. -/
@[symm]
lemma IsSmoothlyConjugate.symm {f : M → M} {g : N → N}
    (hfg : IsSmoothlyConjugate I J n f g) : IsSmoothlyConjugate J I n g f := by
  rcases hfg with ⟨h, hh⟩
  exact ⟨h.symm, hh.symm⟩

/-- Transitivity of $C^n$ smooth conjugacy across charted manifolds. -/
lemma IsSmoothlyConjugate.trans {f : M → M} {g : N → N} {k : P → P}
    (hfg : IsSmoothlyConjugate I J n f g) (hgk : IsSmoothlyConjugate J K n g k) :
    IsSmoothlyConjugate I K n f k := by
  rcases hfg with ⟨h₁, hh₁⟩
  rcases hgk with ⟨h₂, hh₂⟩
  exact ⟨h₁.trans h₂, hh₁.trans hh₂⟩

variable (I M n) in
/-- Smooth $C^n$ conjugacy on a charted manifold $M$ is an `Equivalence` relation on $M \to M$. -/
theorem equivalence_isSmoothlyConjugate :
    Equivalence (IsSmoothlyConjugate I I n : (M → M) → (M → M) → Prop) :=
  ⟨IsSmoothlyConjugate.refl, IsSmoothlyConjugate.symm, IsSmoothlyConjugate.trans⟩

/-- Lowering smoothness order from $n$ to $m \le n$ preserves `Dynamics.IsSmoothlyConjugate`. -/
lemma IsSmoothlyConjugate.of_le {f : M → M} {g : N → N}
    (hfg : IsSmoothlyConjugate I J n f g) (hmn : m ≤ n) :
    IsSmoothlyConjugate I J m f g := by
  rcases hfg with ⟨h, hh⟩
  exact ⟨h.ofLe hmn, hh⟩

/-- Every $C^n$-smoothly conjugate pair of self-maps is topologically conjugate. -/
theorem IsSmoothlyConjugate.isTopologicallyConjugate {f : M → M} {g : N → N}
    (hfg : IsSmoothlyConjugate I J n f g) :
    IsTopologicallyConjugate f g := by
  rcases hfg with ⟨h, hh⟩
  exact ⟨h.toHomeomorph, hh.isTopologicalConjugacy⟩

end Dynamics

end SmoothConjugacy

section TangentialIsotropy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {n : ℕ∞ω}

namespace Diffeomorph

section ReturnEquiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

private lemma tangentSpaceCast_trans_apply (x y z : M) (v : TangentSpace I x) :
    tangentSpaceCast I y z (tangentSpaceCast I x y v) = tangentSpaceCast I x z v := rfl

private lemma mfderiv_tangentSpaceCast_apply (f : M → N) {x y : M} (hxy : x = y)
    (v : TangentSpace I x) :
    mfderiv I J f y (tangentSpaceCast I x y v) =
      tangentSpaceCast J (f x) (f y) (mfderiv I J f x v) := by
  subst hxy
  rfl

/-- Return tangent continuous linear automorphism $\tau_{x_0}(f) \in
\mathrm{Aut}_{\mathbb{K}}^{\mathrm{cont}}(T_{x_0} M)$ of a $C^n$ ($n \ne 0$) self-diffeomorphism
$f$ at a fixed point $f(x_0) = x_0$, obtained by transporting `f.mfderivToContinuousLinearEquiv`
along `hx₀ : f x₀ = x₀`. -/
noncomputable def tangentReturnEquiv (f : M ≃ₘ^n⟮I, I⟯ M) (hn : n ≠ 0) {x₀ : M}
    (hx₀ : f x₀ = x₀) : TangentSpace I x₀ ≃L[𝕜] TangentSpace I x₀ :=
  (f.mfderivToContinuousLinearEquiv hn x₀).trans
    (hx₀ ▸ ContinuousLinearEquiv.refl 𝕜 (TangentSpace I (f x₀)))

/-- Definitional unfolding of `Diffeomorph.tangentReturnEquiv`. -/
lemma tangentReturnEquiv_def (f : M ≃ₘ^n⟮I, I⟯ M) (hn : n ≠ 0) {x₀ : M} (hx₀ : f x₀ = x₀) :
    f.tangentReturnEquiv hn hx₀ =
      (f.mfderivToContinuousLinearEquiv hn x₀).trans
        (hx₀ ▸ ContinuousLinearEquiv.refl 𝕜 (TangentSpace I (f x₀))) := rfl

/-- Expression of `Diffeomorph.tangentReturnEquiv` via `tangentSpaceCast`. -/
lemma tangentReturnEquiv_eq_trans_tangentSpaceCast (f : M ≃ₘ^n⟮I, I⟯ M) (hn : n ≠ 0) {x₀ : M}
    (hx₀ : f x₀ = x₀) :
    f.tangentReturnEquiv hn hx₀ =
      (f.mfderivToContinuousLinearEquiv hn x₀).trans (tangentSpaceCast I (f x₀) x₀) := by
  rw [tangentReturnEquiv_def]
  generalize f x₀ = y at hx₀ ⊢
  subst hx₀
  rfl

/-- Pointwise evaluation of `Diffeomorph.tangentReturnEquiv` via `mfderiv` and
`tangentSpaceCast`. -/
@[simp, grind =]
lemma tangentReturnEquiv_apply (f : M ≃ₘ^n⟮I, I⟯ M) (hn : n ≠ 0) {x₀ : M}
    (hx₀ : f x₀ = x₀) (v : TangentSpace I x₀) :
    f.tangentReturnEquiv hn hx₀ v = tangentSpaceCast I (f x₀) x₀ (mfderiv I I f x₀ v) := by
  rw [tangentReturnEquiv_eq_trans_tangentSpaceCast, ContinuousLinearEquiv.trans_apply]
  exact congrArg (tangentSpaceCast I (f x₀) x₀)
    (DFunLike.congr_fun (f.mfderivToContinuousLinearEquiv_coe hn (x := x₀)) v)

/-- At a fixed point, the return differential of `Diffeomorph.refl I M n` is the identity
continuous linear automorphism of $T_{x_0} M$. -/
@[simp]
lemma tangentReturnEquiv_refl (hn : n ≠ 0) (x₀ : M)
    (hx₀ : Diffeomorph.refl I M n x₀ = x₀ := rfl) :
    (Diffeomorph.refl I M n).tangentReturnEquiv hn hx₀ =
      ContinuousLinearEquiv.refl 𝕜 (TangentSpace I x₀) := by
  ext v
  rw [tangentReturnEquiv_apply, Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- At any point $x_0$, the return differential of $1 \in \mathrm{Diff}^n(M)$ is $1$. -/
@[simp]
lemma tangentReturnEquiv_one (hn : n ≠ 0) (x₀ : M)
    (hx₀ : (1 : M ≃ₘ^n⟮I, I⟯ M) x₀ = x₀ := rfl) :
    (1 : M ≃ₘ^n⟮I, I⟯ M).tangentReturnEquiv hn hx₀ = 1 :=
  tangentReturnEquiv_refl hn x₀ hx₀

/-- Dependent chain rule for `Diffeomorph.tangentReturnEquiv` at a common fixed point $x_0$:
$\tau_{x_0}(f g) = \tau_{x_0}(f) \circ \tau_{x_0}(g)$. -/
theorem tangentReturnEquiv_mul {f g : M ≃ₘ^n⟮I, I⟯ M} (hn : n ≠ 0) {x₀ : M}
    (hf : f x₀ = x₀) (hg : g x₀ = x₀)
    (hfg : (f * g) x₀ = x₀ := by rw [Diffeomorph.mul_apply, hg, hf]) :
    (f * g).tangentReturnEquiv hn hfg =
      f.tangentReturnEquiv hn hf * g.tangentReturnEquiv hn hg := by
  ext v
  rw [tangentReturnEquiv_apply]
  change tangentSpaceCast I ((f * g) x₀) x₀ (mfderiv I I (f * g) x₀ v) =
    f.tangentReturnEquiv hn hf (g.tangentReturnEquiv hn hg v)
  rw [Diffeomorph.coe_mul, f.mfderiv_diffeomorph_comp hn g x₀]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, tangentReturnEquiv_apply]
  rw [mfderiv_tangentSpaceCast_apply f hg, tangentSpaceCast_trans_apply]

/-- Inverse law for `Diffeomorph.tangentReturnEquiv` at a fixed point $x_0$:
$\tau_{x_0}(f^{-1}) = \tau_{x_0}(f)^{-1}$. -/
theorem tangentReturnEquiv_inv {f : M ≃ₘ^n⟮I, I⟯ M} (hn : n ≠ 0) {x₀ : M}
    (hf : f x₀ = x₀)
    (hfinv : f⁻¹ x₀ = x₀ := by rw [Diffeomorph.inv_apply]; exact f.symm_apply_eq.mpr hf.symm) :
    (f⁻¹).tangentReturnEquiv hn hfinv = (f.tangentReturnEquiv hn hf)⁻¹ := by
  apply mul_left_cancel (a := f.tangentReturnEquiv hn hf)
  have hmul_eq := tangentReturnEquiv_mul hn hf hfinv (by rw [Diffeomorph.mul_apply, hfinv, hf])
  refine hmul_eq.symm.trans (Eq.trans ?_ (mul_inv_cancel (f.tangentReturnEquiv hn hf)).symm)
  ext v
  rw [tangentReturnEquiv_apply]
  have hd : mfderiv I I ⇑(f * f⁻¹) x₀ v = mfderiv I I ⇑(1 : M ≃ₘ^n⟮I, I⟯ M) x₀ v :=
    DFunLike.congr_fun
      (mfderiv_congr (I := I) (I' := I) (congrArg DFunLike.coe (mul_inv_cancel f))) v
  change tangentSpaceCast I ((f * f⁻¹) x₀) x₀ (mfderiv I I ⇑(f * f⁻¹) x₀ v) = v
  rw [hd, Diffeomorph.coe_one, mfderiv_id]
  rfl

end ReturnEquiv

section IsotropyHom

/-- The **tangential isotropy representation**
$\tau_{x_0} : \mathrm{Stab}_{\mathrm{Diff}^n(M)}(x_0) \to
\mathrm{Aut}_{\mathbb{K}}^{\mathrm{cont}}(T_{x_0} M)$ of the stabilizer subgroup of $x_0 \in M$
at differentiability order $n \ne 0$. -/
noncomputable def isotropyTangentHom (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (n : ℕ∞ω) (hn : n ≠ 0) (x₀ : M) :
    MulAction.stabilizer (M ≃ₘ^n⟮I, I⟯ M) x₀ →*
      (TangentSpace I x₀ ≃L[𝕜] TangentSpace I x₀) where
  toFun f := f.1.tangentReturnEquiv hn (MulAction.mem_stabilizer_iff.mp f.2)
  map_one' := tangentReturnEquiv_one hn x₀ _
  map_mul' f g := tangentReturnEquiv_mul hn
    (MulAction.mem_stabilizer_iff.mp f.2) (MulAction.mem_stabilizer_iff.mp g.2) _

/-- Definitional unfolding of `Diffeomorph.isotropyTangentHom` in terms of
`Diffeomorph.tangentReturnEquiv`. -/
lemma isotropyTangentHom_def (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (n : ℕ∞ω) (hn : n ≠ 0) (x₀ : M)
    (f : MulAction.stabilizer (M ≃ₘ^n⟮I, I⟯ M) x₀) :
    isotropyTangentHom I M n hn x₀ f =
      f.1.tangentReturnEquiv hn (MulAction.mem_stabilizer_iff.mp f.2) := rfl

section IsotropyHomApply

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pointwise evaluation of `Diffeomorph.isotropyTangentHom` via `mfderiv` and
`tangentSpaceCast`. -/
@[simp, grind =]
lemma isotropyTangentHom_apply (hn : n ≠ 0) (x₀ : M)
    (f : MulAction.stabilizer (M ≃ₘ^n⟮I, I⟯ M) x₀) (v : TangentSpace I x₀) :
    isotropyTangentHom I M n hn x₀ f v =
      tangentSpaceCast I (f.1 x₀) x₀ (mfderiv I I f.1 x₀ v) :=
  tangentReturnEquiv_apply f.1 hn _ v

/-- The tangential isotropy representation sends the identity stabilizer element to $1$. -/
lemma isotropyTangentHom_one (hn : n ≠ 0) (x₀ : M) :
    isotropyTangentHom I M n hn x₀ 1 = 1 :=
  map_one (isotropyTangentHom I M n hn x₀)

/-- Multiplicativity of `Diffeomorph.isotropyTangentHom` on stabilizer elements. -/
lemma isotropyTangentHom_mul (hn : n ≠ 0) (x₀ : M)
    (f g : MulAction.stabilizer (M ≃ₘ^n⟮I, I⟯ M) x₀) :
    isotropyTangentHom I M n hn x₀ (f * g) =
      isotropyTangentHom I M n hn x₀ f * isotropyTangentHom I M n hn x₀ g :=
  map_mul (isotropyTangentHom I M n hn x₀) f g

/-- The tangential isotropy representation preserves group inverses. -/
lemma isotropyTangentHom_inv (hn : n ≠ 0) (x₀ : M)
    (f : MulAction.stabilizer (M ≃ₘ^n⟮I, I⟯ M) x₀) :
    isotropyTangentHom I M n hn x₀ f⁻¹ = (isotropyTangentHom I M n hn x₀ f)⁻¹ :=
  map_inv (isotropyTangentHom I M n hn x₀) f

end IsotropyHomApply

end IsotropyHom

section PeriodicReturnInvariants

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- If $h$ smoothly conjugates $f \in \mathrm{Diff}^n(M)$ to $g \in \mathrm{Diff}^n(N)$ and
$(f^p)(x_0) = x_0$, then $(g^p)(h(x_0)) = h(x_0)$. -/
lemma IsSmoothConjugacy.pow_apply_eq {h : M ≃ₘ^n⟮I, J⟯ N}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) {p : ℕ} {x₀ : M} (hfx₀ : (f ^ p) x₀ = x₀) :
    (g ^ p) (h x₀) = h x₀ :=
  ((hh.pow p).eq x₀).symm.trans (congrArg h hfx₀)

/-- **Periodic-point return differential intertwining**: if $h \in \mathrm{Diff}^n(M, N)$
($n \ne 0$) smoothly conjugates $f \in \mathrm{Diff}^n(M)$ to $g \in \mathrm{Diff}^n(N)$ and
$(f^p)(x_0) = x_0$, then $\tau_{h(x_0)}(g^p) \circ dh_{x_0} = dh_{x_0} \circ \tau_{x_0}(f^p)$ as
continuous $\mathbb{K}$-linear maps $T_{x_0} M \to_L[\mathbb{K}] T_{h(x_0)} N$. -/
theorem IsSmoothConjugacy.tangentReturnEquiv_comp_mfderiv {h : M ≃ₘ^n⟮I, J⟯ N}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0) {p : ℕ} {x₀ : M}
    (hfx₀ : (f ^ p) x₀ = x₀)
    (hgx₀ : (g ^ p) (h x₀) = h x₀ := hh.pow_apply_eq hfx₀) :
    ((g ^ p).tangentReturnEquiv hn hgx₀).toContinuousLinearMap.comp
        (h.mfderivToContinuousLinearEquiv hn x₀).toContinuousLinearMap =
      (h.mfderivToContinuousLinearEquiv hn x₀).toContinuousLinearMap.comp
        ((f ^ p).tangentReturnEquiv hn hfx₀).toContinuousLinearMap := by
  have hsem : Semiconj h ⇑(f ^ p) ⇑(g ^ p) := hh.pow p
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Diffeomorph.mfderivToContinuousLinearEquiv_coe]
  rw [tangentReturnEquiv_apply, tangentReturnEquiv_apply, mfderiv_tangentSpaceCast_apply h hfx₀]
  have hd : mfderiv I J (⇑h ∘ ⇑(f ^ p)) x₀ v = mfderiv I J (⇑(g ^ p) ∘ ⇑h) x₀ v :=
    DFunLike.congr_fun (mfderiv_congr (I := I) (I' := J) hsem.comp_eq) v
  rw [h.mfderiv_diffeomorph_comp hn ⇑(f ^ p) x₀,
    h.mfderiv_comp_diffeomorph hn ⇑(g ^ p) x₀] at hd
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at hd
  exact hd.symm

/-- **Periodic-point return differential conjugacy**: if $h \in \mathrm{Diff}^n(M, N)$ ($n \ne 0$)
smoothly conjugates $f$ to $g$ and $(f^p)(x_0) = x_0$, then $dh_{x_0}$ conjugates the return
automorphism $\tau_{x_0}(f^p)$ to $\tau_{h(x_0)}(g^p)$:
$\tau_{h(x_0)}(g^p) = dh_{x_0} \circ \tau_{x_0}(f^p) \circ (dh_{x_0})^{-1}$. -/
theorem IsSmoothConjugacy.tangentReturnEquiv_pow_eq {h : M ≃ₘ^n⟮I, J⟯ N}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0) {p : ℕ} {x₀ : M}
    (hfx₀ : (f ^ p) x₀ = x₀)
    (hgx₀ : (g ^ p) (h x₀) = h x₀ := hh.pow_apply_eq hfx₀) :
    (g ^ p).tangentReturnEquiv hn hgx₀ =
      ((h.mfderivToContinuousLinearEquiv hn x₀).symm.trans
        ((f ^ p).tangentReturnEquiv hn hfx₀)).trans
        (h.mfderivToContinuousLinearEquiv hn x₀) := by
  ext w
  have hinter := hh.tangentReturnEquiv_comp_mfderiv hn hfx₀ hgx₀
  have hw := DFunLike.congr_fun hinter ((h.mfderivToContinuousLinearEquiv hn x₀).symm w)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.trans_apply] using hw

/-- **Determinant invariance of periodic-point return differentials**: if
$h \in \mathrm{Diff}^n(M, N)$ ($n \ne 0$) smoothly conjugates $f$ to $g$ and $(f^p)(x_0) = x_0$,
then $\det(\tau_{h(x_0)}(g^p)) = \det(\tau_{x_0}(f^p))$. -/
theorem IsSmoothConjugacy.det_tangentReturnEquiv_eq_of_isSmoothConjugacy
    {h : M ≃ₘ^n⟮I, J⟯ N} {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0) {p : ℕ} {x₀ : M}
    (hfx₀ : (f ^ p) x₀ = x₀)
    (hgx₀ : (g ^ p) (h x₀) = h x₀ := hh.pow_apply_eq hfx₀) :
    LinearMap.det ((g ^ p).tangentReturnEquiv hn hgx₀).toLinearMap =
      LinearMap.det ((f ^ p).tangentReturnEquiv hn hfx₀).toLinearMap := by
  rw [hh.tangentReturnEquiv_pow_eq hn hfx₀ hgx₀]
  exact LinearMap.det_conj ((f ^ p).tangentReturnEquiv hn hfx₀).toLinearMap
    (h.mfderivToContinuousLinearEquiv hn x₀).toLinearEquiv

/-- **Linear-spectrum invariance of periodic-point return differentials**: if
$h \in \mathrm{Diff}^n(M, N)$ ($n \ne 0$) smoothly conjugates $f$ to $g$ and $(f^p)(x_0) = x_0$,
then the $\mathbb{K}$-linear endomorphisms $\tau_{h(x_0)}(g^p)$ and $\tau_{x_0}(f^p)$ have
identical spectrum $\sigma_{\mathbb{K}}$ in `Module.End 𝕜`. -/
theorem IsSmoothConjugacy.spectrum_tangentReturnEquiv_eq_of_isSmoothConjugacy
    {h : M ≃ₘ^n⟮I, J⟯ N} {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0) {p : ℕ} {x₀ : M}
    (hfx₀ : (f ^ p) x₀ = x₀)
    (hgx₀ : (g ^ p) (h x₀) = h x₀ := hh.pow_apply_eq hfx₀) :
    spectrum 𝕜 ((g ^ p).tangentReturnEquiv hn hgx₀).toLinearMap =
      spectrum 𝕜 ((f ^ p).tangentReturnEquiv hn hfx₀).toLinearMap := by
  have heq : ((g ^ p).tangentReturnEquiv hn hgx₀).toLinearMap =
      LinearEquiv.conjAlgEquiv 𝕜 (h.mfderivToContinuousLinearEquiv hn x₀).toLinearEquiv
        ((f ^ p).tangentReturnEquiv hn hfx₀).toLinearMap := by
    rw [hh.tangentReturnEquiv_pow_eq hn hfx₀ hgx₀]
    rfl
  rw [heq]
  exact AlgEquiv.spectrum_eq
    (LinearEquiv.conjAlgEquiv 𝕜 (h.mfderivToContinuousLinearEquiv hn x₀).toLinearEquiv) _

/-- **Continuous-operator spectrum invariance of periodic-point return differentials**: if
$h \in \mathrm{Diff}^n(M, N)$ ($n \ne 0$) smoothly conjugates $f$ to $g$ and $(f^p)(x_0) = x_0$,
then $\tau_{h(x_0)}(g^p)$ and $\tau_{x_0}(f^p)$ have identical spectrum $\sigma_{\mathbb{K}}$ in
the Banach/normed operator algebra `TangentSpace _ _ →L[𝕜] TangentSpace _ _`. -/
theorem IsSmoothConjugacy.spectrum_clm_tangentReturnEquiv_eq_of_isSmoothConjugacy
    {h : M ≃ₘ^n⟮I, J⟯ N} {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0) {p : ℕ} {x₀ : M}
    (hfx₀ : (f ^ p) x₀ = x₀)
    (hgx₀ : (g ^ p) (h x₀) = h x₀ := hh.pow_apply_eq hfx₀) :
    spectrum 𝕜 ((g ^ p).tangentReturnEquiv hn hgx₀).toContinuousLinearMap =
      spectrum 𝕜 ((f ^ p).tangentReturnEquiv hn hfx₀).toContinuousLinearMap := by
  have heq : ((g ^ p).tangentReturnEquiv hn hgx₀).toContinuousLinearMap =
      (h.mfderivToContinuousLinearEquiv hn x₀).conjContinuousAlgEquiv
        ((f ^ p).tangentReturnEquiv hn hfx₀).toContinuousLinearMap := by
    rw [hh.tangentReturnEquiv_pow_eq hn hfx₀ hgx₀]
    rfl
  rw [heq]
  exact AlgEquiv.spectrum_eq
    (h.mfderivToContinuousLinearEquiv hn x₀).conjContinuousAlgEquiv.toAlgEquiv _

/-- **Trace invariance of periodic-point return differentials**: on finite-dimensional manifolds
(`[FiniteDimensional 𝕜 E]`), if $h \in \mathrm{Diff}^n(M, N)$ ($n \ne 0$) smoothly conjugates $f$
to $g$ and $(f^p)(x_0) = x_0$, then $\mathrm{tr}(\tau_{h(x_0)}(g^p)) =
\mathrm{tr}(\tau_{x_0}(f^p))$. -/
theorem IsSmoothConjugacy.trace_tangentReturnEquiv_eq_of_isSmoothConjugacy
    [FiniteDimensional 𝕜 E]
    {h : M ≃ₘ^n⟮I, J⟯ N} {f : M ≃ₘ^n⟮I, I⟯ M} {g : N ≃ₘ^n⟮J, J⟯ N}
    (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0) {p : ℕ} {x₀ : M}
    (hfx₀ : (f ^ p) x₀ = x₀)
    (hgx₀ : (g ^ p) (h x₀) = h x₀ := hh.pow_apply_eq hfx₀) :
    LinearMap.trace 𝕜 (TangentSpace J (h x₀))
        ((g ^ p).tangentReturnEquiv hn hgx₀).toLinearMap =
      LinearMap.trace 𝕜 (TangentSpace I x₀)
        ((f ^ p).tangentReturnEquiv hn hfx₀).toLinearMap := by
  let e := (h.mfderivToContinuousLinearEquiv hn x₀).toLinearEquiv
  have : FiniteDimensional 𝕜 (TangentSpace I x₀) :=
    (tangentSpaceCastModel I x₀).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional 𝕜 (TangentSpace J (h x₀)) := e.finiteDimensional
  have heq : ((g ^ p).tangentReturnEquiv hn hgx₀).toLinearMap =
      e.conj ((f ^ p).tangentReturnEquiv hn hfx₀).toLinearMap := by
    rw [hh.tangentReturnEquiv_pow_eq hn hfx₀ hgx₀]
    rfl
  rw [heq, e.conj_apply, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
    LinearMap.id_comp]

end PeriodicReturnInvariants

end Diffeomorph

end TangentialIsotropy

section RealMultiplierRigidity

namespace Diffeomorph

/-- **One-dimensional periodic-multiplier invariance**: if $h \in \mathrm{Diff}^n(\mathbb{R})$
($n \ne 0$) smoothly conjugates $f \in \mathrm{Diff}^n(\mathbb{R})$ to
$g \in \mathrm{Diff}^n(\mathbb{R})$ and $(f^p)(x_0) = x_0$, then
$(f^p)'(x_0) = (g^p)'(h(x_0))$. -/
theorem IsSmoothConjugacy.deriv_pow_eq_real {n : ℕ∞ω}
    {h f g : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0)
    {p : ℕ} {x₀ : ℝ} (hfx₀ : (f ^ p) x₀ = x₀) :
    deriv ⇑(f ^ p) x₀ = deriv ⇑(g ^ p) (h x₀) := by
  have hsem : Semiconj h ⇑(f ^ p) ⇑(g ^ p) := hh.pow p
  have hh_diff : Differentiable ℝ h := h.differentiable hn
  have hhs_diff : Differentiable ℝ h.symm := h.symm.differentiable hn
  have hfp_diff : Differentiable ℝ ⇑(f ^ p) := (f ^ p).differentiable hn
  have hgp_diff : Differentiable ℝ ⇑(g ^ p) := (g ^ p).differentiable hn
  have hd : deriv (⇑h ∘ ⇑(f ^ p)) x₀ = deriv (⇑(g ^ p) ∘ ⇑h) x₀ :=
    congrArg (fun u : ℝ → ℝ ↦ deriv u x₀) hsem.comp_eq
  rw [deriv_comp x₀ (hh_diff _) (hfp_diff x₀),
    deriv_comp x₀ (hgp_diff (h x₀)) (hh_diff x₀), hfx₀] at hd
  have hinv : deriv h.symm (h x₀) * deriv h x₀ = 1 := by
    have h1 := congrArg (fun u : ℝ → ℝ ↦ deriv u x₀) (funext h.symm_apply_apply : h.symm ∘ h = id)
    simpa only [deriv_comp x₀ (hhs_diff (h x₀)) (hh_diff x₀), deriv_id] using h1
  have hne : deriv h x₀ ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  exact mul_left_cancel₀ hne (hd.trans (mul_comm _ _))

/-- Fixed-point multiplier invariance ($p = 1$) on $\mathbb{R}$: if $h \in
\mathrm{Diff}^n(\mathbb{R})$ ($n \ne 0$) smoothly conjugates $f$ to $g$ and $f(x_0) = x_0$, then
$f'(x_0) = g'(h(x_0))$. -/
theorem IsSmoothConjugacy.deriv_eq_real {n : ℕ∞ω}
    {h f g : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hh : h.IsSmoothConjugacy f g) (hn : n ≠ 0)
    {x₀ : ℝ} (hfx₀ : f x₀ = x₀) :
    deriv f x₀ = deriv g (h x₀) := by
  simpa only [pow_one] using hh.deriv_pow_eq_real hn (p := 1) (by simpa only [pow_one] using hfx₀)

/-- Smooth linear dilation $\delta_2(x) = 2x$ on $\mathbb{R}$ at smoothness order $n$. -/
noncomputable def realDilationTwo (n : ℕ∞ω) : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  Diffeomorph.smulAdd n (2 : ℝ) (0 : ℝ) two_ne_zero

/-- Definitional unfolding of `Diffeomorph.realDilationTwo` via `Diffeomorph.smulAdd`. -/
lemma realDilationTwo_def (n : ℕ∞ω) :
    realDilationTwo n = Diffeomorph.smulAdd n (2 : ℝ) (0 : ℝ) two_ne_zero := rfl

/-- Evaluating `Diffeomorph.realDilationTwo n` at `x` gives `2 * x`. -/
@[simp, grind =]
lemma realDilationTwo_apply (n : ℕ∞ω) (x : ℝ) : realDilationTwo n x = 2 * x := by
  simp [realDilationTwo_def]

/-- Evaluating `(Diffeomorph.realDilationTwo n).symm` at `y` gives `2⁻¹ * y`. -/
@[simp]
lemma realDilationTwo_symm_apply (n : ℕ∞ω) (y : ℝ) : (realDilationTwo n).symm y = 2⁻¹ * y := by
  simp [realDilationTwo_def]

/-- The derivative of `Diffeomorph.realDilationTwo n` is identically `2`. -/
@[simp]
lemma deriv_realDilationTwo (n : ℕ∞ω) (x : ℝ) : deriv ⇑(realDilationTwo n) x = 2 := by
  have hfn : (⇑(realDilationTwo n) : ℝ → ℝ) = fun y ↦ (2 : ℝ) * y :=
    funext (realDilationTwo_apply n)
  rw [hfn, deriv_const_mul_field, deriv_id'', mul_one]

/-- Smooth linear dilation $\delta_3(x) = 3x$ on $\mathbb{R}$ at smoothness order $n$. -/
noncomputable def realDilationThree (n : ℕ∞ω) : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  Diffeomorph.smulAdd n (3 : ℝ) (0 : ℝ) three_ne_zero

/-- Definitional unfolding of `Diffeomorph.realDilationThree` via `Diffeomorph.smulAdd`. -/
lemma realDilationThree_def (n : ℕ∞ω) :
    realDilationThree n = Diffeomorph.smulAdd n (3 : ℝ) (0 : ℝ) three_ne_zero := rfl

/-- Evaluating `Diffeomorph.realDilationThree n` at `x` gives `3 * x`. -/
@[simp, grind =]
lemma realDilationThree_apply (n : ℕ∞ω) (x : ℝ) : realDilationThree n x = 3 * x := by
  simp [realDilationThree_def]

/-- Evaluating `(Diffeomorph.realDilationThree n).symm` at `y` gives `3⁻¹ * y`. -/
@[simp]
lemma realDilationThree_symm_apply (n : ℕ∞ω) (y : ℝ) : (realDilationThree n).symm y = 3⁻¹ * y := by
  simp [realDilationThree_def]

/-- The derivative of `Diffeomorph.realDilationThree n` is identically `3`. -/
@[simp]
lemma deriv_realDilationThree (n : ℕ∞ω) (x : ℝ) : deriv ⇑(realDilationThree n) x = 3 := by
  have hfn : (⇑(realDilationThree n) : ℝ → ℝ) = fun y ↦ (3 : ℝ) * y :=
    funext (realDilationThree_apply n)
  rw [hfn, deriv_const_mul_field, deriv_id'', mul_one]

/-- The unique fixed point of `Diffeomorph.realDilationTwo n` is `0`. -/
@[simp]
lemma fixedPoints_realDilationTwo (n : ℕ∞ω) : fixedPoints ⇑(realDilationTwo n) = {0} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, realDilationTwo_apply, mem_singleton_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The unique fixed point of `Diffeomorph.realDilationThree n` is `0`. -/
@[simp]
lemma fixedPoints_realDilationThree (n : ℕ∞ω) : fixedPoints ⇑(realDilationThree n) = {0} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, realDilationThree_apply, mem_singleton_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Diffeomorph

namespace Homeomorph

private lemma continuous_oddRpow_ite {α : ℝ} (hα : 0 < α) :
    Continuous (fun x : ℝ ↦ if 0 ≤ x then x ^ α else -((-x) ^ α)) := by
  have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
  refine continuous_if_le continuous_const continuous_id
    (Continuous.continuousOn (Real.continuous_rpow_const hα.le))
    (Continuous.continuousOn ((Real.continuous_rpow_const hα.le).comp continuous_neg).neg) ?_
  intro x hx
  rw [← hx, neg_zero, h0, neg_zero]

private lemma oddRpow_ite_inv_apply {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (if 0 ≤ (if 0 ≤ x then x ^ α else -((-x) ^ α))
      then (if 0 ≤ x then x ^ α else -((-x) ^ α)) ^ α⁻¹
      else -((-(if 0 ≤ x then x ^ α else -((-x) ^ α))) ^ α⁻¹)) = x := by
  split_ifs with hx hpos hneg
  · rw [← Real.rpow_mul hx, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  · exact False.elim (hpos (Real.rpow_nonneg hx α))
  · exfalso
    have hnx : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
    have hrp : 0 < (-x) ^ α := Real.rpow_pos_of_pos hnx α
    linarith
  · have hnx : 0 ≤ -x := (neg_pos.mpr (lt_of_not_ge hx)).le
    rw [neg_neg, ← Real.rpow_mul hnx, mul_inv_cancel₀ hα.ne', Real.rpow_one, neg_neg]

/-- The explicit odd real-power homeomorphism $\psi_\alpha : \mathbb{R} \simeq_t \mathbb{R}$ for
$\alpha > 0$, sending $x \ge 0$ to $x^\alpha$ and $x < 0$ to $-(-x)^\alpha$, with inverse
$\psi_{\alpha^{-1}}$. -/
noncomputable def oddRpowHomeomorph {α : ℝ} (hα : 0 < α) : ℝ ≃ₜ ℝ where
  toFun x := if 0 ≤ x then x ^ α else -((-x) ^ α)
  invFun y := if 0 ≤ y then y ^ α⁻¹ else -((-y) ^ α⁻¹)
  left_inv x := by exact oddRpow_ite_inv_apply hα x
  right_inv y := by
    simpa only [inv_inv] using oddRpow_ite_inv_apply (inv_pos.mpr hα) y
  continuous_toFun := by exact continuous_oddRpow_ite hα
  continuous_invFun := by exact continuous_oddRpow_ite (inv_pos.mpr hα)

/-- Explicit underlying map of `Homeomorph.oddRpowHomeomorph`. -/
lemma oddRpowHomeomorph_def {α : ℝ} (hα : 0 < α) :
    ⇑(oddRpowHomeomorph hα) = fun x : ℝ ↦ if 0 ≤ x then x ^ α else -((-x) ^ α) := rfl

/-- Pointwise evaluation formula for `Homeomorph.oddRpowHomeomorph`. -/
@[simp, grind =]
lemma oddRpowHomeomorph_apply {α : ℝ} (hα : 0 < α) (x : ℝ) :
    oddRpowHomeomorph hα x = if 0 ≤ x then x ^ α else -((-x) ^ α) := rfl

/-- The inverse of `Homeomorph.oddRpowHomeomorph hα` is `oddRpowHomeomorph (inv_pos.mpr hα)`. -/
@[simp]
lemma oddRpowHomeomorph_symm {α : ℝ} (hα : 0 < α) :
    (oddRpowHomeomorph hα).symm = oddRpowHomeomorph (inv_pos.mpr hα) := by
  ext y
  rfl

/-- `Homeomorph.oddRpowHomeomorph hα` fixes `0`. -/
lemma oddRpowHomeomorph_zero {α : ℝ} (hα : 0 < α) : oddRpowHomeomorph hα 0 = 0 := by
  simp [oddRpowHomeomorph_apply, Real.zero_rpow hα.ne']

/-- On nonnegative reals $x \ge 0$, `Homeomorph.oddRpowHomeomorph hα` acts as $x^\alpha$. -/
lemma oddRpowHomeomorph_of_nonneg {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    oddRpowHomeomorph hα x = x ^ α := by
  rw [oddRpowHomeomorph_apply, ite_eq_left hx]

/-- On negative reals $x < 0$, `Homeomorph.oddRpowHomeomorph hα` acts as $-(-x)^\alpha$. -/
lemma oddRpowHomeomorph_of_neg {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : x < 0) :
    oddRpowHomeomorph hα x = -((-x) ^ α) := by
  rw [oddRpowHomeomorph_apply, ite_eq_right (not_le.mpr hx)]

/-- Equivariance $\psi_\alpha(c \cdot x) = c^\alpha \psi_\alpha(x)$ of `oddRpowHomeomorph` under
positive scaling $c > 0$. -/
lemma oddRpowHomeomorph_mul_pos {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    oddRpowHomeomorph hα (c * x) = c ^ α * oddRpowHomeomorph hα x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [oddRpowHomeomorph_of_nonneg hα (mul_nonneg hc.le hx),
      oddRpowHomeomorph_of_nonneg hα hx, Real.mul_rpow hc.le hx]
  · have hcx : c * x < 0 := mul_neg_of_pos_of_neg hc hx
    have hnx : 0 ≤ -x := (neg_pos.mpr hx).le
    rw [oddRpowHomeomorph_of_neg hα hcx, oddRpowHomeomorph_of_neg hα hx,
      show -(c * x) = c * (-x) by ring, Real.mul_rpow hc.le hnx, mul_neg]

/-- Log-ratio exponent $\alpha = \log 3 / \log 2$ conjugating $x \mapsto 2x$ to $x \mapsto 3x$. -/
noncomputable def logThreeDivLogTwo : ℝ := Real.log 3 / Real.log 2

/-- Definitional unfolding of `Homeomorph.logThreeDivLogTwo`. -/
lemma logThreeDivLogTwo_def : logThreeDivLogTwo = Real.log 3 / Real.log 2 := rfl

/-- Explicit positivity guard $0 < \log 3 / \log 2$ deduced from $0 < \log 2$ and $0 < \log 3$. -/
lemma logThreeDivLogTwo_pos : 0 < logThreeDivLogTwo :=
  div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)) (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- At $\alpha = \log 3 / \log 2 > 0$ (`Homeomorph.logThreeDivLogTwo_pos`, guarded via
$0 < \log 2$ and $0 < \log 3$), the odd power homeomorphism $\psi_\alpha$ is an explicit
topological conjugacy from `Diffeomorph.realDilationTwo n` ($x \mapsto 2x$) to
`Diffeomorph.realDilationThree n` ($x \mapsto 3x$). -/
theorem isTopologicalConjugacy_oddRpow_realDilation (n : ℕ∞ω) :
    (oddRpowHomeomorph logThreeDivLogTwo_pos).IsTopologicalConjugacy
      ⇑(Diffeomorph.realDilationTwo n) ⇑(Diffeomorph.realDilationThree n) := by
  intro x
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h2α : (2 : ℝ) ^ logThreeDivLogTwo = 3 := by
    rw [logThreeDivLogTwo_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [Diffeomorph.realDilationTwo_apply, Diffeomorph.realDilationThree_apply,
    oddRpowHomeomorph_mul_pos logThreeDivLogTwo_pos (by norm_num : (0 : ℝ) < 2) x, h2α]

end Homeomorph

namespace Dynamics

/-- The linear dilations $\delta_2(x) = 2x$ and $\delta_3(x) = 3x$ on $\mathbb{R}$ are
topologically conjugate (`Dynamics.IsTopologicallyConjugate`). -/
theorem isTopologicallyConjugate_realDilationTwo_three (n : ℕ∞ω) :
    IsTopologicallyConjugate ⇑(Diffeomorph.realDilationTwo n) ⇑(Diffeomorph.realDilationThree n) :=
  ⟨Homeomorph.oddRpowHomeomorph Homeomorph.logThreeDivLogTwo_pos,
    Homeomorph.isTopologicalConjugacy_oddRpow_realDilation n⟩

/-- For every nonzero smoothness order $n \ne 0$, the linear dilations $\delta_2(x) = 2x$ and
$\delta_3(x) = 3x$ are **not** $C^n$-smoothly conjugate on $\mathbb{R}$. -/
theorem not_isSmoothlyConjugate_realDilationTwo_three {n : ℕ∞ω} (hn : n ≠ 0) :
    ¬ IsSmoothlyConjugate 𝓘(ℝ) 𝓘(ℝ) n
        ⇑(Diffeomorph.realDilationTwo n) ⇑(Diffeomorph.realDilationThree n) := by
  rintro ⟨h, hh⟩
  have hfix0 : Diffeomorph.realDilationTwo n 0 = 0 := by simp
  have hh0_mem : h 0 ∈ fixedPoints ⇑(Diffeomorph.realDilationThree n) := by
    rw [← hh.image_fixedPoints]
    exact ⟨0, hfix0, rfl⟩
  rw [Diffeomorph.fixedPoints_realDilationThree, mem_singleton_iff] at hh0_mem
  have hderiv := hh.deriv_eq_real hn hfix0
  rw [hh0_mem, Diffeomorph.deriv_realDilationTwo, Diffeomorph.deriv_realDilationThree] at hderiv
  norm_num at hderiv

/-- Combined $C^0$ versus $C^n$ ($n \ne 0$) separation theorem on $\mathbb{R}$: $\delta_2(x) = 2x$
and $\delta_3(x) = 3x$ are topologically conjugate in $\mathrm{Homeo}(\mathbb{R})$ via an odd
power homeomorphism, yet admit no $C^n$ smooth conjugacy for any $n \ne 0$. -/
theorem isTopologicallyConjugate_and_not_isSmoothlyConjugate_realDilationTwo_three
    {n : ℕ∞ω} (hn : n ≠ 0) :
    IsTopologicallyConjugate
        ⇑(Diffeomorph.realDilationTwo n) ⇑(Diffeomorph.realDilationThree n) ∧
      ¬ IsSmoothlyConjugate 𝓘(ℝ) 𝓘(ℝ) n
        ⇑(Diffeomorph.realDilationTwo n) ⇑(Diffeomorph.realDilationThree n) :=
  ⟨isTopologicallyConjugate_realDilationTwo_three n,
    not_isSmoothlyConjugate_realDilationTwo_three hn⟩

/-- Nontrivial positive and negative witnesses for $C^n$ smooth conjugacy ($n \ne 0$) on
$\mathbb{R}$: translations $x \mapsto x + 1$ and $x \mapsto x + 2$ are distinct yet $C^n$-smoothly
conjugate (via $x \mapsto 2x$), while dilations $x \mapsto 2x$ and $x \mapsto 3x$ are topologically
conjugate yet not $C^n$-smoothly conjugate. -/
theorem exists_nontrivial_isSmoothlyConjugate_and_not {n : ℕ∞ω} (hn : n ≠ 0) :
    (∃ f g : ℝ → ℝ, f ≠ g ∧ IsSmoothlyConjugate 𝓘(ℝ) 𝓘(ℝ) n f g) ∧
      (∃ f g : ℝ → ℝ, IsTopologicallyConjugate f g ∧ ¬ IsSmoothlyConjugate 𝓘(ℝ) 𝓘(ℝ) n f g) := by
  refine ⟨⟨(· + (1 : ℝ)), (· + (2 : ℝ)), ?_, ⟨Diffeomorph.realDilationTwo n, fun x ↦ ?_⟩⟩,
    ⟨⇑(Diffeomorph.realDilationTwo n), ⇑(Diffeomorph.realDilationThree n),
      isTopologicallyConjugate_and_not_isSmoothlyConjugate_realDilationTwo_three hn⟩⟩
  · intro hfg
    have h0 := congrFun hfg 0
    norm_num at h0
  · simp only [Diffeomorph.realDilationTwo_apply]
    ring

end Dynamics

end RealMultiplierRigidity
