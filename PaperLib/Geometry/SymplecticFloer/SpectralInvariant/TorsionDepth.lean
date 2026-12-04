module

public import PaperLib.Geometry.SymplecticFloer.SpectralInvariant.Basic

import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Contravariant Persistence Modules, Torsion Depth, and Universal-Coefficient Poincaré Duality

In filtered Hamiltonian Floer theory over $\mathbb{Z}$, applying contravariant functors such as
$\mathrm{Ext}^1(\mathrm{HF}_k^{\le \tau}(H), \mathbb{Z})$ and filtered Floer cohomology
$\mathrm{HF}^{2n-k}_{\le \tau}(H)$ produces contravariant persistence modules over $\mathbb{R}$
equipped with restriction maps $i^*_{\tau_1, \tau_2} \colon E(\tau_2) \to E(\tau_1)$ ($\tau_1 \le
\tau_2$) and global comparison maps $i^*_{\tau} \colon E_{\infty} \to E(\tau)$ satisfying
$i^*_{\tau_1, \tau_2} \circ i^*_{\tau_2} = i^*_{\tau_1}$.

This module develops the general algebra of contravariant persistence modules (`TauCeti.Floer`):

- **Cokernel-versus-image characterization** (`ker_mk_range_eq_iff_range_eq`):
  $\mathrm{coker}(i^*_{\tau}) = \mathrm{coker}(i^*_{\tau, \tau + \kappa})$ (equality of quotient
  kernels in $E(\tau)$) holds if and only if $\mathrm{im}(i^*_{\tau}) =
  \mathrm{im}(i^*_{\tau, \tau + \kappa})$.
- **Stabilization depth (`torsionDepth`) vs. vanishing depth (`vanishingDepth`)**:
  `torsionDepth` ($\beta_{\mathrm{tor}} \in [0, +\infty]$) measures stabilization of images to
  $\mathrm{im}(i^*_{\tau})$, whereas `vanishingDepth` measures complete vanishing
  $i^*_{\tau, \tau + \kappa} = 0$. The two coincide whenever $i^*_{\tau} = 0$ for all $\tau$
  (e.g. when global homology is torsion-free so $E_{\infty} = 0$), while any nontrivial element of
  $\mathrm{im}(i^*_{\tau_0})$ forces `vanishingDepth = ⊤` even when `torsionDepth = 0`.
- **Contravariant interleaving Lipschitz stability** (`hasTorsionDepthBound_of_interleaving`,
  `torsionDepth_le_add_of_interleaving`, `abs_torsionDepth_toReal_sub_le_of_interleaving`):
  if $E_1$ and $E_2$ are contravariantly interleaved with shift $\kappa \ge 0$ and global
  surjection $C_{12, \infty} \colon E_{1, \infty} \twoheadrightarrow E_{2, \infty}$, then
  $\beta_{\mathrm{tor}}(E_1) \le \beta_{\mathrm{tor}}(E_2) + \kappa$.
- **Universal-coefficient Poincaré duality sandwich** (`nonvanishing_kronecker_at_shift`,
  `poincare_duality_torsion_depth_bounds`): given natural short-exact universal-coefficient rows
  $0 \to T(\tau) \xrightarrow{f_{\tau}} V(\tau) \xrightarrow{g_{\tau}} \mathrm{Hom}(H(\tau), R) \to
  0$ compatible with covariant persistence on $H(\tau)$ and contravariant persistence on $T(\tau)$
  and $V(\tau)$, any class $\alpha \in V_{\infty}$ with cohomological threshold $-c$ satisfies
  $g_{-c + \kappa}(i^*_{-c + \kappa}(\alpha)) \neq 0$ for every vanishing-depth bound $\kappa > 0$
  (and hence for every stabilization bound $\kappa > 0$ when $i^*_{-c} = 0$ on $T_{\infty}$),
  yielding the torsion-depth Poincaré duality inequalities
  $0 \le c(\overline{H}, a) + \inf\{c(H, b) \mid \Pi(a, b) \neq 0\} \le \beta_{\mathrm{tor}}(H)$.
- **`[Nontrivial]` finite-bar and infinite-bar witnesses** (`finiteBarModule`,
  `infiniteBarModule`): (1) a $2$-torsion bar on $[0, 1)$ with `torsionDepth = vanishingDepth = 1`;
  (2) an infinite $2$-torsion bar on $[0, \infty)$ with $E_{\infty} = \mathbb{Z}/2\mathbb{Z}$,
  `torsionDepth = 0`, `vanishingDepth = ⊤`, and failure of Kronecker nonvanishing at stabilization
  depth without $f_{\tau_0} \circ i^T_{\tau_0} = 0$.

## Main declarations

- `TauCeti.Floer.ContravariantPersistenceModule`,
  `TauCeti.Floer.ContravariantPersistenceModule.ker_mk_range_eq_iff_range_eq`,
  `TauCeti.Floer.ContravariantPersistenceModule.HasTorsionDepthBound`,
  `TauCeti.Floer.ContravariantPersistenceModule.torsionDepth`,
  `TauCeti.Floer.ContravariantPersistenceModule.HasVanishingDepthBound`,
  `TauCeti.Floer.ContravariantPersistenceModule.vanishingDepth`,
  `TauCeti.Floer.ContravariantPersistenceModule.torsionDepth_eq_vanishingDepth_of_fromInf_zero`,
  `TauCeti.Floer.ContravariantPersistenceModule.vanishingDepth_eq_top_of_fromInf_ne_zero`:
  contravariant persistence modules, stabilization depth, and vanishing depth.
- `TauCeti.Floer.hasTorsionDepthBound_of_interleaving`,
  `TauCeti.Floer.torsionDepth_le_add_of_interleaving`,
  `TauCeti.Floer.abs_torsionDepth_toReal_sub_le_of_interleaving`:
  contravariant interleaving stability.
- `TauCeti.Floer.nonvanishing_kronecker_at_shift`,
  `TauCeti.Floer.nonvanishing_kronecker_of_hasTorsionDepthBound`,
  `TauCeti.Floer.poincare_duality_torsion_depth_bounds`:
  universal-coefficient diagram chase and corrected integral Poincaré duality bounds.
- `TauCeti.Floer.finiteBarModule`, `TauCeti.Floer.torsionDepth_finiteBarModule`,
  `TauCeti.Floer.infiniteBarModule`,
  `TauCeti.Floer.torsionDepth_infiniteBarModule_lt_vanishingDepth`:
  `[Nontrivial]` finite-bar and infinite-bar separating witnesses.
-/

public section

noncomputable section

open Function Set
open scoped ENNReal

namespace TauCeti.Floer

/-! ### Contravariant persistence modules, stabilization depth, and vanishing depth -/

/-- A **contravariant persistence module** over $\mathbb{R}$ consists of additive abelian groups
$E(\tau)$ ($\tau \in \mathbb{R}$), a limit group $E_{\infty}$, restriction homomorphisms
$i^*_{\tau_1, \tau_2} \colon E(\tau_2) \to+ E(\tau_1)$ for $\tau_1 \le \tau_2$, and global
homomorphisms $i^*_{\tau} \colon E_{\infty} \to+ E(\tau)$ satisfying functoriality and
$i^*_{\tau_1, \tau_2} \circ i^*_{\tau_2} = i^*_{\tau_1}$. -/
structure ContravariantPersistenceModule where
  /-- Level abelian group $E(\tau)$ at filtration threshold $\tau \in \mathbb{R}$. -/
  obj : ℝ → Type*
  /-- Limit abelian group $E_{\infty}$. -/
  infObj : Type*
  /-- `AddCommGroup` structure on each $E(\tau)$. -/
  [instAddCommGroupObj : ∀ τ, AddCommGroup (obj τ)]
  /-- `AddCommGroup` structure on $E_{\infty}$. -/
  [instAddCommGroupInf : AddCommGroup infObj]
  /-- Contravariant restriction map $i^*_{\tau_1, \tau_2} \colon E(\tau_2) \to+ E(\tau_1)$. -/
  res : ∀ {τ₁ τ₂ : ℝ}, τ₁ ≤ τ₂ → obj τ₂ →+ obj τ₁
  /-- Global restriction map $i^*_{\tau} \colon E_{\infty} \to+ E(\tau)$. -/
  fromInf : ∀ τ : ℝ, infObj →+ obj τ
  /-- Identity law $i^*_{\tau, \tau} = \mathrm{id}$. -/
  res_refl : ∀ τ : ℝ, res (le_refl τ) = AddMonoidHom.id (obj τ)
  /-- Transitivity $i^*_{\tau_1, \tau_2} \circ i^*_{\tau_2, \tau_3} = i^*_{\tau_1, \tau_3}$. -/
  res_trans : ∀ {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ ≤ τ₂) (h₂₃ : τ₂ ≤ τ₃),
    (res h₁₂).comp (res h₂₃) = res (h₁₂.trans h₂₃)
  /-- Compatibility $i^*_{\tau_1, \tau_2} \circ i^*_{\tau_2} = i^*_{\tau_1}$. -/
  res_comp_fromInf : ∀ {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂),
    (res h).comp (fromInf τ₂) = fromInf τ₁

attribute [instance] ContravariantPersistenceModule.instAddCommGroupObj
attribute [instance] ContravariantPersistenceModule.instAddCommGroupInf

namespace ContravariantPersistenceModule

variable (E : ContravariantPersistenceModule)

/-- Pointwise evaluation of `res_refl`. -/
@[simp]
theorem res_refl_apply (τ : ℝ) (x : E.obj τ) : E.res (le_refl τ) x = x :=
  congr($((E.res_refl τ)) x)

/-- Pointwise evaluation of `res_trans`. -/
theorem res_res {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ ≤ τ₂) (h₂₃ : τ₂ ≤ τ₃) (x : E.obj τ₃) :
    E.res h₁₂ (E.res h₂₃ x) = E.res (h₁₂.trans h₂₃) x :=
  congr($((E.res_trans h₁₂ h₂₃)) x)

/-- Pointwise evaluation of `res_comp_fromInf`. -/
@[simp]
theorem res_fromInf {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) (x : E.infObj) :
    E.res h (E.fromInf τ₂ x) = E.fromInf τ₁ x :=
  congr($((E.res_comp_fromInf h)) x)

/-- The image of $i^*_{\tau}$ is always contained in the image of $i^*_{\tau, \tau'}$ for
$\tau \le \tau'$. -/
theorem range_fromInf_le_range_res {τ τ' : ℝ} (h : τ ≤ τ') :
    (E.fromInf τ).range ≤ (E.res h).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨E.fromInf τ' x, E.res_fromInf h x⟩

/-- **Cokernel-versus-image equivalence:** the canonical quotient maps
$E(\tau) \to E(\tau) / \mathrm{im}(i^*_{\tau})$ and
$E(\tau) \to E(\tau) / \mathrm{im}(i^*_{\tau, \tau'})$ have identical kernels if and only if
$\mathrm{im}(i^*_{\tau}) = \mathrm{im}(i^*_{\tau, \tau'})$. -/
theorem ker_mk_range_eq_iff_range_eq {τ τ' : ℝ} (h : τ ≤ τ') :
    (QuotientAddGroup.mk' (E.fromInf τ).range).ker =
      (QuotientAddGroup.mk' (E.res h).range).ker ↔
      (E.fromInf τ).range = (E.res h).range := by
  rw [QuotientAddGroup.ker_mk', QuotientAddGroup.ker_mk']

/-- Uniform stabilization-depth bound $\kappa \ge 0$: for every $\tau \in \mathbb{R}$,
$\mathrm{im}(i^*_{\tau, \tau + \kappa}) = \mathrm{im}(i^*_{\tau})$. -/
def HasTorsionDepthBound (κ : ℝ) : Prop :=
  ∃ hκ : 0 ≤ κ, ∀ τ : ℝ, (E.res (by linarith : τ ≤ τ + κ)).range = (E.fromInf τ).range

/-- Definitional characterization of `HasTorsionDepthBound`. -/
theorem hasTorsionDepthBound_def (κ : ℝ) :
    E.HasTorsionDepthBound κ ↔
      ∃ hκ : 0 ≤ κ, ∀ τ : ℝ, (E.res (by linarith : τ ≤ τ + κ)).range = (E.fromInf τ).range :=
  Iff.rfl

/-- Elementwise characterization of `HasTorsionDepthBound`: $\kappa \ge 0$ and every
$x \in E(\tau + \kappa)$ restricts at $\tau$ into $\mathrm{im}(i^*_{\tau})$. -/
theorem hasTorsionDepthBound_iff (κ : ℝ) :
    E.HasTorsionDepthBound κ ↔
      ∃ hκ : 0 ≤ κ, ∀ (τ : ℝ) (x : E.obj (τ + κ)),
        E.res (by linarith : τ ≤ τ + κ) x ∈ (E.fromInf τ).range := by
  refine ⟨fun ⟨hκ, h⟩ ↦ ⟨hκ, fun τ x ↦ h τ ▸ ⟨x, rfl⟩⟩, fun ⟨hκ, h⟩ ↦ ⟨hκ, fun τ ↦ ?_⟩⟩
  refine le_antisymm ?_ (E.range_fromInf_le_range_res _)
  rintro _ ⟨x, rfl⟩
  exact h τ x

/-- Monotonicity of `HasTorsionDepthBound`: if $\kappa \le \kappa'$ and $\kappa$ bounds the
stabilization depth, so does $\kappa'$. -/
theorem HasTorsionDepthBound.mono {E : ContravariantPersistenceModule} {κ κ' : ℝ}
    (h : E.HasTorsionDepthBound κ) (hle : κ ≤ κ') :
    E.HasTorsionDepthBound κ' := by
  obtain ⟨hκ, hstab⟩ := (E.hasTorsionDepthBound_iff κ).mp h
  refine (E.hasTorsionDepthBound_iff κ').mpr ⟨hκ.trans hle, fun τ x ↦ ?_⟩
  have h1 : τ ≤ τ + κ := by linarith
  have h2 : τ + κ ≤ τ + κ' := by linarith
  rw [← E.res_res h1 h2 x]
  exact hstab τ (E.res h2 x)

/-- The **torsion (stabilization) depth** $\beta_{\mathrm{tor}}(E) \in [0, +\infty]$ of a
contravariant persistence module $E$. -/
def torsionDepth : ℝ≥0∞ :=
  sInf ((fun κ : ℝ ↦ ENNReal.ofReal κ) '' {κ : ℝ | E.HasTorsionDepthBound κ})

/-- Definitional characterization of `torsionDepth`. -/
theorem torsionDepth_def :
    E.torsionDepth =
      sInf ((fun κ : ℝ ↦ ENNReal.ofReal κ) '' {κ : ℝ | E.HasTorsionDepthBound κ}) := by
  rfl

/-- Every stabilization bound $\kappa$ upper-bounds `torsionDepth`. -/
theorem torsionDepth_le_of_hasTorsionDepthBound {κ : ℝ} (h : E.HasTorsionDepthBound κ) :
    E.torsionDepth ≤ ENNReal.ofReal κ :=
  sInf_le ⟨κ, h, rfl⟩

/-- `torsionDepth < ⊤` if and only if $E$ admits a finite stabilization bound $\kappa$. -/
theorem torsionDepth_lt_top_iff :
    E.torsionDepth < ⊤ ↔ ∃ κ : ℝ, E.HasTorsionDepthBound κ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨κ, hκ⟩ ↦
    (E.torsionDepth_le_of_hasTorsionDepthBound hκ).trans_lt ENNReal.ofReal_lt_top⟩
  rw [torsionDepth_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨κ, hκ, rfl⟩, -⟩ := hlt
  exact ⟨κ, hκ⟩

/-- Every real number strictly above `torsionDepth.toReal` (when `torsionDepth < ⊤`) is a
stabilization bound. -/
theorem hasTorsionDepthBound_of_torsionDepth_lt {κ : ℝ}
    (hlt : E.torsionDepth < ENNReal.ofReal κ) : E.HasTorsionDepthBound κ := by
  rw [torsionDepth_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨κ₀, hκ₀, rfl⟩, hlt₀⟩ := hlt
  have hκ_pos : 0 < κ := by
    by_contra! hle
    simp [ENNReal.ofReal_of_nonpos hle] at hlt₀
  exact hκ₀.mono ((ENNReal.ofReal_lt_ofReal_iff hκ_pos).mp hlt₀).le

/-- Uniform **vanishing-depth bound** $\kappa \ge 0$: for every $\tau \in \mathbb{R}$,
$i^*_{\tau, \tau + \kappa} = 0$. -/
def HasVanishingDepthBound (κ : ℝ) : Prop :=
  ∃ hκ : 0 ≤ κ, ∀ τ : ℝ, E.res (by linarith : τ ≤ τ + κ) = 0

/-- Definitional characterization of `HasVanishingDepthBound`. -/
theorem hasVanishingDepthBound_def (κ : ℝ) :
    E.HasVanishingDepthBound κ ↔
      ∃ hκ : 0 ≤ κ, ∀ τ : ℝ, E.res (by linarith : τ ≤ τ + κ) = 0 := Iff.rfl

/-- The **vanishing depth** $\beta_{\mathrm{van}}(E) \in [0, +\infty]$ of $E$. -/
def vanishingDepth : ℝ≥0∞ :=
  sInf ((fun κ : ℝ ↦ ENNReal.ofReal κ) '' {κ : ℝ | E.HasVanishingDepthBound κ})

/-- Definitional characterization of `vanishingDepth`. -/
theorem vanishingDepth_def :
    E.vanishingDepth =
      sInf ((fun κ : ℝ ↦ ENNReal.ofReal κ) '' {κ : ℝ | E.HasVanishingDepthBound κ}) := by
  rfl

/-- Every vanishing-depth bound is a stabilization-depth bound (since $\mathrm{im}(i^*_{\tau})
\subseteq \mathrm{im}(i^*_{\tau, \tau + \kappa}) = 0$ forces both ranges to be $\bot$). -/
theorem HasVanishingDepthBound.hasTorsionDepthBound {E : ContravariantPersistenceModule} {κ : ℝ}
    (h : E.HasVanishingDepthBound κ) : E.HasTorsionDepthBound κ := by
  obtain ⟨hκ, hvan⟩ := h
  refine ⟨hκ, fun τ ↦ ?_⟩
  have hr : (E.res (by linarith : τ ≤ τ + κ)).range = ⊥ := by
    rw [hvan τ, AddMonoidHom.range_zero]
  have hle := E.range_fromInf_le_range_res (by linarith : τ ≤ τ + κ)
  rw [hr, le_bot_iff] at hle
  rw [hr, hle]

/-- `torsionDepth ≤ vanishingDepth` always holds. -/
theorem torsionDepth_le_vanishingDepth : E.torsionDepth ≤ E.vanishingDepth := by
  rw [vanishingDepth_def, le_sInf_iff]
  rintro _ ⟨κ, hκ, rfl⟩
  exact E.torsionDepth_le_of_hasTorsionDepthBound hκ.hasTorsionDepthBound

/-- When every global map $i^*_{\tau} = 0$ (for instance when $E_{\infty}$ is trivial, i.e., global
Floer/quantum homology is torsion-free), `HasTorsionDepthBound` and `HasVanishingDepthBound` are
equivalent. -/
theorem hasTorsionDepthBound_iff_hasVanishingDepthBound_of_fromInf_zero
    (hzero : ∀ τ : ℝ, E.fromInf τ = 0) (κ : ℝ) :
    E.HasTorsionDepthBound κ ↔ E.HasVanishingDepthBound κ := by
  refine ⟨fun ⟨hκ, hstab⟩ ↦ ⟨hκ, fun τ ↦ ?_⟩, HasVanishingDepthBound.hasTorsionDepthBound⟩
  ext x
  have hx : E.res (by linarith : τ ≤ τ + κ) x ∈ (E.fromInf τ).range :=
    hstab τ ▸ ⟨x, rfl⟩
  rw [hzero τ, AddMonoidHom.range_zero] at hx
  exact hx

/-- When $i^*_{\tau} = 0$ for all $\tau$, `torsionDepth = vanishingDepth`. -/
theorem torsionDepth_eq_vanishingDepth_of_fromInf_zero
    (hzero : ∀ τ : ℝ, E.fromInf τ = 0) :
    E.torsionDepth = E.vanishingDepth := by
  simp only [torsionDepth_def, vanishingDepth_def,
    E.hasTorsionDepthBound_iff_hasVanishingDepthBound_of_fromInf_zero hzero]

/-- Conversely, if some global element $x \in E_{\infty}$ has nonzero image $i^*_{\tau_0}(x) \neq 0$
(as happens for pure-torsion quantum homology such as $\mathbb{R}P^n$ over $\mathbb{Z}$), then no
finite vanishing-depth bound exists and `vanishingDepth = ⊤`. -/
theorem vanishingDepth_eq_top_of_fromInf_ne_zero {τ₀ : ℝ} {x : E.infObj}
    (hx : E.fromInf τ₀ x ≠ 0) : E.vanishingDepth = ⊤ := by
  rw [vanishingDepth_def, eq_top_iff, le_sInf_iff]
  rintro _ ⟨κ, ⟨hκ, hvan⟩, rfl⟩
  exfalso
  have h1 := E.res_fromInf (by linarith : τ₀ ≤ τ₀ + κ) x
  rw [hvan τ₀, AddMonoidHom.zero_apply] at h1
  exact hx h1.symm

end ContravariantPersistenceModule

/-! ### Contravariant interleaving and Lipschitz stability of `torsionDepth` -/

section Interleaving

/-- **Contravariant interleaving stability:** let $E_1, E_2$ be
contravariant persistence modules, let $\kappa = c_{12} + c_{21} \ge 0$, and suppose contravariant
continuation maps
$C_{12, \tau} \colon E_1(\tau + c_{12}) \to+ E_2(\tau)$ and
$C_{21, \tau} \colon E_2(\tau + c_{21}) \to+ E_1(\tau)$ commute with restrictions and global maps
from $C_{12, \infty} \colon E_{1, \infty} \to+ E_{2, \infty}$, with $C_{12, \infty}$ surjective and
$C_{21, \tau} \circ C_{12, \tau + c_{21}} = i^*_{1; \tau, \tau + \kappa}$.
Then for every stabilization bound $\beta$ of $E_2$, $\beta + (c_{12} + c_{21})$ is a stabilization
bound of $E_1$. -/
theorem hasTorsionDepthBound_of_interleaving
    (E₁ E₂ : ContravariantPersistenceModule)
    {c₁₂ c₂₁ : ℝ} (hc : 0 ≤ c₁₂ + c₂₁)
    (C₁₂ : ∀ τ : ℝ, E₁.obj (τ + c₁₂) →+ E₂.obj τ)
    (C₂₁ : ∀ τ : ℝ, E₂.obj (τ + c₂₁) →+ E₁.obj τ)
    (C₁₂Inf : E₁.infObj →+ E₂.infObj)
    (hsurj : Surjective C₁₂Inf)
    (hC₁₂_res : ∀ {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) (x : E₁.obj (τ₂ + c₁₂)),
      E₂.res h (C₁₂ τ₂ x) = C₁₂ τ₁ (E₁.res (add_le_add_left h c₁₂) x))
    (hC₁₂_inf : ∀ (τ : ℝ) (x : E₁.infObj),
      C₁₂ τ (E₁.fromInf (τ + c₁₂) x) = E₂.fromInf τ (C₁₂Inf x))
    (hcomp : ∀ (τ : ℝ) (x : E₁.obj (τ + c₂₁ + c₁₂)),
      C₂₁ τ (C₁₂ (τ + c₂₁) x) = E₁.res (by linarith : τ ≤ τ + c₂₁ + c₁₂) x)
    {β : ℝ} (hβ : E₂.HasTorsionDepthBound β) :
    E₁.HasTorsionDepthBound (β + (c₁₂ + c₂₁)) := by
  obtain ⟨hβ_nn, hstab₂⟩ := (E₂.hasTorsionDepthBound_iff β).mp hβ
  refine (E₁.hasTorsionDepthBound_iff (β + (c₁₂ + c₂₁))).mpr ⟨by linarith, fun τ a' ↦ ?_⟩
  have h_eq1 : τ + (β + (c₁₂ + c₂₁)) = (τ + c₂₁ + β) + c₁₂ := by ring
  let a₁ : E₁.obj ((τ + c₂₁ + β) + c₁₂) :=
    E₁.res (le_of_eq h_eq1.symm) a'
  have hb_mem : E₂.res (by linarith : τ + c₂₁ ≤ τ + c₂₁ + β) (C₁₂ (τ + c₂₁ + β) a₁) ∈
      (E₂.fromInf (τ + c₂₁)).range := hstab₂ (τ + c₂₁) (C₁₂ (τ + c₂₁ + β) a₁)
  obtain ⟨bInf, hbInf⟩ := hb_mem
  obtain ⟨aInf, rfl⟩ := hsurj bInf
  refine ⟨aInf, ?_⟩
  have hlhs : C₂₁ τ (E₂.fromInf (τ + c₂₁) (C₁₂Inf aInf)) = E₁.fromInf τ aInf := by
    rw [← hC₁₂_inf (τ + c₂₁) aInf, hcomp τ (E₁.fromInf (τ + c₂₁ + c₁₂) aInf),
      E₁.res_fromInf (by linarith : τ ≤ τ + c₂₁ + c₁₂) aInf]
  have hrhs : C₂₁ τ (E₂.res (by linarith : τ + c₂₁ ≤ τ + c₂₁ + β) (C₁₂ (τ + c₂₁ + β) a₁)) =
      E₁.res (by linarith : τ ≤ τ + (β + (c₁₂ + c₂₁))) a' := by
    rw [hC₁₂_res (by linarith : τ + c₂₁ ≤ τ + c₂₁ + β) a₁, hcomp τ]
    simp only [a₁, E₁.res_res]
  exact hlhs.symm.trans ((congrArg (C₂₁ τ) hbInf).trans hrhs)

/-- `ENNReal` torsion-depth interleaving inequality
$\beta_{\mathrm{tor}}(E_1) \le \beta_{\mathrm{tor}}(E_2) + \mathrm{ofReal}(c_{12} + c_{21})$. -/
theorem torsionDepth_le_add_of_interleaving
    (E₁ E₂ : ContravariantPersistenceModule)
    {c₁₂ c₂₁ : ℝ} (hc : 0 ≤ c₁₂ + c₂₁)
    (C₁₂ : ∀ τ : ℝ, E₁.obj (τ + c₁₂) →+ E₂.obj τ)
    (C₂₁ : ∀ τ : ℝ, E₂.obj (τ + c₂₁) →+ E₁.obj τ)
    (C₁₂Inf : E₁.infObj →+ E₂.infObj)
    (hsurj : Surjective C₁₂Inf)
    (hC₁₂_res : ∀ {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) (x : E₁.obj (τ₂ + c₁₂)),
      E₂.res h (C₁₂ τ₂ x) = C₁₂ τ₁ (E₁.res (add_le_add_left h c₁₂) x))
    (hC₁₂_inf : ∀ (τ : ℝ) (x : E₁.infObj),
      C₁₂ τ (E₁.fromInf (τ + c₁₂) x) = E₂.fromInf τ (C₁₂Inf x))
    (hcomp : ∀ (τ : ℝ) (x : E₁.obj (τ + c₂₁ + c₁₂)),
      C₂₁ τ (C₁₂ (τ + c₂₁) x) = E₁.res (by linarith : τ ≤ τ + c₂₁ + c₁₂) x) :
    E₁.torsionDepth ≤ E₂.torsionDepth + ENNReal.ofReal (c₁₂ + c₂₁) := by
  by_cases htop : E₂.torsionDepth = ⊤
  · simp [htop]
  obtain ⟨β₀, hβ₀⟩ := E₂.torsionDepth_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop)
  have hE1_lt_top : E₁.torsionDepth < ⊤ :=
    (E₁.torsionDepth_le_of_hasTorsionDepthBound
      (hasTorsionDepthBound_of_interleaving E₁ E₂ hc C₁₂ C₂₁ C₁₂Inf hsurj
        hC₁₂_res hC₁₂_inf hcomp hβ₀)).trans_lt ENNReal.ofReal_lt_top
  refine le_of_forall_gt fun u hu ↦ ?_
  by_cases hutop : u = ⊤
  · exact hutop ▸ hE1_lt_top
  have hreal_lt : E₂.torsionDepth.toReal + (c₁₂ + c₂₁) < u.toReal := by
    have hsum_ne_top : E₂.torsionDepth + ENNReal.ofReal (c₁₂ + c₂₁) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩
    have hlt_toReal := (ENNReal.toReal_lt_toReal hsum_ne_top hutop).mpr hu
    rwa [ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at hlt_toReal
  let β : ℝ := (E₂.torsionDepth.toReal + (u.toReal - (c₁₂ + c₂₁))) / 2
  have hβ_gt : E₂.torsionDepth.toReal < β := by change _ < (_ + _) / 2; linarith
  have hβ_lt_enn : E₂.torsionDepth < ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hβ_gt)).mpr hβ_gt
  have hβ_bound : E₂.HasTorsionDepthBound β := E₂.hasTorsionDepthBound_of_torsionDepth_lt hβ_lt_enn
  have hE1 := hasTorsionDepthBound_of_interleaving E₁ E₂ hc C₁₂ C₂₁ C₁₂Inf hsurj
    hC₁₂_res hC₁₂_inf hcomp hβ_bound
  refine (E₁.torsionDepth_le_of_hasTorsionDepthBound hE1).trans_lt ?_
  have hu_pos : 0 < u.toReal := by
    have : 0 ≤ E₂.torsionDepth.toReal := ENNReal.toReal_nonneg
    linarith
  rw [← ENNReal.ofReal_toReal hutop]
  refine (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr ?_
  change (_ + _) / 2 + (c₁₂ + c₂₁) < u.toReal
  linarith

/-- Symmetric real Lipschitz inequality
$|\beta_{\mathrm{tor}}(E_1) - \beta_{\mathrm{tor}}(E_2)| \le \kappa$ when both torsion depths are
finite and mutually interleaved with shift $\kappa \ge 0$. -/
theorem abs_torsionDepth_toReal_sub_le_of_interleaving
    {E₁ E₂ : ContravariantPersistenceModule} {κ : ℝ} (hκ : 0 ≤ κ)
    (h1 : E₁.torsionDepth ≠ ⊤) (h2 : E₂.torsionDepth ≠ ⊤)
    (hle₁₂ : E₁.torsionDepth ≤ E₂.torsionDepth + ENNReal.ofReal κ)
    (hle₂₁ : E₂.torsionDepth ≤ E₁.torsionDepth + ENNReal.ofReal κ) :
    |E₁.torsionDepth.toReal - E₂.torsionDepth.toReal| ≤ κ := by
  have hr1 : E₁.torsionDepth.toReal ≤ E₂.torsionDepth.toReal + κ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2, ENNReal.ofReal_ne_top⟩) hle₁₂
    rwa [ENNReal.toReal_add h2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hκ] at this
  have hr2 : E₂.torsionDepth.toReal ≤ E₁.torsionDepth.toReal + κ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩) hle₂₁
    rwa [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hκ] at this
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end Interleaving

/-! ### Universal-coefficient diagram chase and Poincaré duality bounds -/

section UniversalCoefficientPoincareDuality

/-- **Universal-coefficient Kronecker nonvanishing at shifted level:**
suppose at levels $\tau_0 < \tau_1$ we have universal-coefficient exact rows
$T(\tau) \xrightarrow{f_{\tau}} V(\tau) \xrightarrow{g_{\tau}}$ ($\ker g_{\tau} \le \mathrm{im}
f_{\tau}$) with commutative restriction square $i^V_{\tau_0, \tau_1} \circ f_{\tau_1} =
f_{\tau_0} \circ i^T_{\tau_0, \tau_1}$. If $i^V_{\tau_0}(\alpha) \neq 0$ while
$f_{\tau_0} \circ i^T_{\tau_0, \tau_1} = 0$, then $g_{\tau_1}(i^V_{\tau_1}(\alpha)) \neq 0$. -/
theorem nonvanishing_kronecker_at_shift
    {T₀ T₁ V₀ V₁ Q₁ : Type*}
    [AddCommGroup T₀] [AddCommGroup T₁] [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup Q₁]
    (f₀ : T₀ →+ V₀) (f₁ : T₁ →+ V₁) (g₁ : V₁ →+ Q₁)
    (resT : T₁ →+ T₀) (resV : V₁ →+ V₀)
    (hexact₁ : g₁.ker ≤ f₁.range)
    (hcomm : ∀ t : T₁, resV (f₁ t) = f₀ (resT t))
    (hvan : ∀ t : T₁, f₀ (resT t) = 0)
    {v₁ : V₁} (hv₀ : resV v₁ ≠ 0) :
    g₁ v₁ ≠ 0 := by
  intro hg0
  obtain ⟨t₁, ht₁⟩ := hexact₁ hg0
  apply hv₀
  rw [← ht₁, hcomm t₁, hvan t₁]

/-- Specialization of `nonvanishing_kronecker_at_shift` to a `ContravariantPersistenceModule` $T$
satisfying `HasTorsionDepthBound κ` when the global torsion map vanishes at the base level
($f_{\tau_0} \circ i^T_{\tau_0} = 0$, e.g. $T_{\infty} = 0$ when total homology is torsion-free).
-/
theorem nonvanishing_kronecker_of_hasTorsionDepthBound
    (T V : ContravariantPersistenceModule)
    {Q : ℝ → Type*} [∀ τ, AddCommGroup (Q τ)]
    (f : ∀ τ : ℝ, T.obj τ →+ V.obj τ)
    (g : ∀ τ : ℝ, V.obj τ →+ Q τ)
    (hexact : ∀ τ : ℝ, (g τ).ker ≤ (f τ).range)
    (hcomm : ∀ {τ₀ τ₁ : ℝ} (h : τ₀ ≤ τ₁) (t : T.obj τ₁),
      V.res h (f τ₁ t) = f τ₀ (T.res h t))
    {τ₀ κ : ℝ} (hT : T.HasTorsionDepthBound κ)
    (hglob_zero : ∀ x : T.infObj, f τ₀ (T.fromInf τ₀ x) = 0)
    {α : V.infObj} (hα : V.fromInf τ₀ α ≠ 0) :
    g (τ₀ + κ) (V.fromInf (τ₀ + κ) α) ≠ 0 := by
  obtain ⟨hκ, hstab⟩ := (T.hasTorsionDepthBound_iff κ).mp hT
  have hle : τ₀ ≤ τ₀ + κ := by linarith
  have hv₀ : V.res hle (V.fromInf (τ₀ + κ) α) ≠ 0 := by
    rwa [V.res_fromInf hle α]
  refine nonvanishing_kronecker_at_shift (f τ₀) (f (τ₀ + κ)) (g (τ₀ + κ))
    (T.res hle) (V.res hle) (hexact (τ₀ + κ)) (hcomm hle) (fun t ↦ ?_) hv₀
  obtain ⟨x, hx⟩ := hstab τ₀ t
  rw [← hx, hglob_zero x]

/-- **Universal-coefficient Poincaré duality sandwich:**
let $H^{\le \tau}$ be a filtered homology system mapping via $\iota_{\tau} \colon H^{\le \tau} \to+
B$ into total homology $B$ such that every $\tau$-filtered class $b_0 \in H^{\le \tau}$ has
spectral invariant $c(b) \le \tau$ for $b = \iota_{\tau}(b_0)$; let $T, V$ be contravariant
persistence modules linked by exact UCT rows
$T(\tau) \xrightarrow{f_{\tau}} V(\tau) \xrightarrow{g_{\tau}} (H^{\le \tau} \to+ \mathbb{Z})$
whose Kronecker evaluation satisfies $(g_{\tau}(i^V_{\tau}(\alpha)))(b_0) = P_a(\iota_{\tau} b_0)$
for a class $a$ with dual spectral value $c_{\mathrm{bar}} \in \mathbb{R}$ characterized by:
(1) subadditivity $0 \le c_{\mathrm{bar}} + c(b)$ whenever $P_a(b) \neq 0$, and
(2) cohomological persistence $i^V_{\tau}(\alpha) \neq 0$ for every $\tau > -c_{\mathrm{bar}}$.
If $T_{\infty}$ acts trivially through $f_{\tau}$ ($f_{\tau} \circ i^T_{\tau} = 0$, e.g.
$T_{\infty} = 0$) and $\beta_{\mathrm{tor}}(T) < \infty$, then there exists $b \in B$ with
$P_a(b) \neq 0$, and the infimum $I = \inf\{c(b) \mid P_a(b) \neq 0\} \in \mathbb{R}$
satisfies $0 \le c_{\mathrm{bar}} + I \le \beta_{\mathrm{tor}}(T)$. -/
theorem poincare_duality_torsion_depth_bounds
    {B : Type*} [AddCommGroup B]
    {H : ℝ → Type*} [∀ τ, AddCommGroup (H τ)]
    (ι : ∀ τ : ℝ, H τ →+ B)
    (cSpec : B → ℝ)
    (hcSpec_le : ∀ (τ : ℝ) (b₀ : H τ), cSpec (ι τ b₀) ≤ τ)
    (pairA : B →+ ℤ)
    (T V : ContravariantPersistenceModule)
    (f : ∀ τ : ℝ, T.obj τ →+ V.obj τ)
    (g : ∀ τ : ℝ, V.obj τ →+ (H τ →+ ℤ))
    (hexact : ∀ τ : ℝ, (g τ).ker ≤ (f τ).range)
    (hcomm : ∀ {τ₀ τ₁ : ℝ} (h : τ₀ ≤ τ₁) (t : T.obj τ₁),
      V.res h (f τ₁ t) = f τ₀ (T.res h t))
    (hglob_zero : ∀ (τ : ℝ) (x : T.infObj), f τ (T.fromInf τ x) = 0)
    {α : V.infObj} {cbar : ℝ}
    (hkron : ∀ (τ : ℝ) (b₀ : H τ), g τ (V.fromInf τ α) b₀ = pairA (ι τ b₀))
    (hsubadd : ∀ b : B, pairA b ≠ 0 → 0 ≤ cbar + cSpec b)
    (hpersist : ∀ τ : ℝ, -cbar < τ → V.fromInf τ α ≠ 0)
    (hfin : T.torsionDepth < ⊤) :
    let S : Set ℝ := cSpec '' {b : B | pairA b ≠ 0}
    S.Nonempty ∧ BddBelow S ∧
      0 ≤ cbar + sInf S ∧ cbar + sInf S ≤ T.torsionDepth.toReal := by
  intro S
  have hexists_eps : ∀ ε : ℝ, 0 < ε →
      ∃ b : B, pairA b ≠ 0 ∧ cSpec b ≤ -cbar + T.torsionDepth.toReal + 2 * ε := by
    intro ε hε
    let τ₀ : ℝ := -cbar + ε
    let κ : ℝ := T.torsionDepth.toReal + ε
    have hκ_pos : 0 < κ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hlt_enn : T.torsionDepth < ENNReal.ofReal κ := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hκ_pos).mpr (by change _ < _ + ε; linarith)
    have hTκ : T.HasTorsionDepthBound κ := T.hasTorsionDepthBound_of_torsionDepth_lt hlt_enn
    have hα_ne : V.fromInf τ₀ α ≠ 0 := hpersist τ₀ (by change -cbar < -cbar + ε; linarith)
    have hg_ne := nonvanishing_kronecker_of_hasTorsionDepthBound T V f g hexact hcomm hTκ
      (hglob_zero τ₀) hα_ne
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : H (τ₀ + κ), g (τ₀ + κ) (V.fromInf (τ₀ + κ) α) b₀ ≠ 0 := by
      by_contra! hall
      exact hg_ne (AddMonoidHom.ext hall)
    rw [hkron (τ₀ + κ) b₀] at hb₀
    refine ⟨ι (τ₀ + κ) b₀, hb₀, ?_⟩
    exact (hcSpec_le (τ₀ + κ) b₀).trans (by change (-cbar + ε) + (_ + ε) ≤ _; linarith)
  obtain ⟨b₁, hb₁, -⟩ := hexists_eps 1 zero_lt_one
  have hS_ne : S.Nonempty := ⟨cSpec b₁, b₁, hb₁, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-cbar, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    linarith [hsubadd b hb]
  have hlow : 0 ≤ cbar + sInf S := by
    have hle : -cbar ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨b, hb, rfl⟩
      linarith [hsubadd b hb]
    linarith
  have hhigh : cbar + sInf S ≤ T.torsionDepth.toReal := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨b, hb, hble⟩ := hexists_eps (δ / 3) (by positivity)
    have hinf_le : sInf S ≤ cSpec b := csInf_le hS_bdd ⟨b, hb, rfl⟩
    linarith
  exact ⟨hS_ne, hS_bdd, hlow, hhigh⟩

end UniversalCoefficientPoincareDuality

/-! ### `[Nontrivial]` finite-bar and infinite-bar separating witnesses -/

section Witnesses

/-- Submodule/subgroup fiber $E(\tau) \le \mathbb{Z}/2\mathbb{Z}$ of the finite $2$-torsion bar
supported on $[0, 1)$. -/
def finiteBarSubgroup (τ : ℝ) : AddSubgroup (ZMod 2) where
  carrier := {x : ZMod 2 | ¬ (0 ≤ τ ∧ τ < 1) → x = 0}
  zero_mem' _ := rfl
  add_mem' {a b} ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' {a} ha h := by rw [ha h, neg_zero]

/-- Restriction homomorphism $E(\tau_2) \to+ E(\tau_1)$ for `finiteBarSubgroup`. -/
def finiteBarRes {τ₁ τ₂ : ℝ} (_ : τ₁ ≤ τ₂) : finiteBarSubgroup τ₂ →+ finiteBarSubgroup τ₁ where
  toFun x := if h1 : 0 ≤ τ₁ ∧ τ₁ < 1 then ⟨x.1, fun hnot ↦ absurd h1 hnot⟩ else 0
  map_zero' := by
    split_ifs <;> rfl
  map_add' x y := by
    split_ifs with h1
    · rfl
    · simp

@[simp]
private lemma finiteBarRes_val {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) (x : finiteBarSubgroup τ₂) :
    (finiteBarRes h x).1 = if 0 ≤ τ₁ ∧ τ₁ < 1 then x.1 else 0 := by
  change (if h1 : 0 ≤ τ₁ ∧ τ₁ < 1 then (⟨x.1, _⟩ : finiteBarSubgroup τ₁) else 0).1 = _
  split_ifs <;> rfl

/-- Finite $2$-torsion bar persistence module supported on $[0, 1)$:
$E(\tau) \cong \mathbb{Z}/2\mathbb{Z}$ for $\tau \in [0, 1)$, $E(\tau) = 0$ otherwise, and
$E_{\infty} = 0$, with identity restrictions inside $[0, 1)$ and zero restrictions elsewhere. -/
def finiteBarModule : ContravariantPersistenceModule where
  obj τ := finiteBarSubgroup τ
  infObj := Unit
  res := finiteBarRes
  fromInf _ := 0
  res_refl τ := by
    ext x
    by_cases hτ : 0 ≤ τ ∧ τ < 1
    · simp [hτ]
    · simp [hτ, x.2 hτ]
  res_trans {τ₁ τ₂ τ₃} h₁₂ h₂₃ := by
    ext x
    by_cases h1 : 0 ≤ τ₁ ∧ τ₁ < 1
    · by_cases h3 : 0 ≤ τ₃ ∧ τ₃ < 1
      · have h2 : 0 ≤ τ₂ ∧ τ₂ < 1 := ⟨h1.1.trans h₁₂, lt_of_le_of_lt h₂₃ h3.2⟩
        simp [h1, h2]
      · have hx0 : x.1 = 0 := x.2 h3
        by_cases h2 : 0 ≤ τ₂ ∧ τ₂ < 1 <;> simp [h1, h2, hx0]
    · simp [h1]
  res_comp_fromInf _ := by ext x; simp

/-- **`[Nontrivial]` finite-bar witness:** `finiteBarModule` has exact stabilization and vanishing
depth equal to $1$:
`finiteBarModule.torsionDepth = 1` and `finiteBarModule.vanishingDepth = 1`. -/
theorem torsionDepth_finiteBarModule :
    finiteBarModule.torsionDepth = 1 ∧ finiteBarModule.vanishingDepth = 1 := by
  have heq : finiteBarModule.torsionDepth = finiteBarModule.vanishingDepth :=
    finiteBarModule.torsionDepth_eq_vanishingDepth_of_fromInf_zero fun _ ↦ rfl
  suffices hvan1 : finiteBarModule.vanishingDepth = 1 by exact ⟨heq.trans hvan1, hvan1⟩
  refine le_antisymm ?_ ?_
  · have hbound1 : finiteBarModule.HasVanishingDepthBound 1 := by
      refine ⟨zero_le_one, fun τ ↦ ?_⟩
      change finiteBarRes (by linarith : τ ≤ τ + 1) = 0
      ext x
      rw [finiteBarRes_val, AddMonoidHom.zero_apply, AddSubgroup.coe_zero]
      split_ifs with h1
      · exact x.2 fun h2 ↦ by linarith
      · rfl
    have hle : finiteBarModule.vanishingDepth ≤ ENNReal.ofReal 1 :=
      sInf_le ⟨(1 : ℝ), hbound1, rfl⟩
    simpa using hle
  · rw [ContravariantPersistenceModule.vanishingDepth_def, le_sInf_iff]
    rintro _ ⟨κ, ⟨hκ, hvan⟩, rfl⟩
    by_contra! hlt
    have hκ_lt1 : κ < 1 := by
      have : ENNReal.ofReal κ < ENNReal.ofReal 1 := by simpa using hlt
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp this
    have h0 : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 1 := ⟨le_refl 0, zero_lt_one⟩
    have hκ_mem : 0 ≤ (0 : ℝ) + κ ∧ (0 : ℝ) + κ < 1 := ⟨by linarith, by linarith⟩
    let x1 : finiteBarSubgroup (0 + κ) := ⟨(1 : ZMod 2), fun hnot ↦ absurd hκ_mem hnot⟩
    have hx_zero : (finiteBarRes (by linarith : (0 : ℝ) ≤ 0 + κ) x1).1 = 0 := by
      have hz : finiteBarModule.res (by linarith : (0 : ℝ) ≤ 0 + κ) x1 = 0 :=
        congr($((hvan 0)) x1)
      exact congrArg Subtype.val hz
    have hx_one : (finiteBarRes (by linarith : (0 : ℝ) ≤ 0 + κ) x1).1 = 1 := by
      rw [finiteBarRes_val]
      simp [h0, x1]
    exact one_ne_zero (hx_one.symm.trans hx_zero)

/-- Infinite $2$-torsion bar persistence module on $\mathbb{R}$ with global limit
$E_{\infty} = \mathbb{Z}/2\mathbb{Z}$ (modeling pure-torsion Floer homology such as
$\mathbb{R}P^n$ over $\mathbb{Z}$): here $E(\tau) = \mathbb{Z}/2\mathbb{Z}$ for all $\tau \in
\mathbb{R}$ with $i^*_{\tau_1, \tau_2} = \mathrm{id}$ and $i^*_{\tau} = \mathrm{id}$. -/
def infiniteBarModule : ContravariantPersistenceModule where
  obj _ := ZMod 2
  infObj := ZMod 2
  res _ := AddMonoidHom.id (ZMod 2)
  fromInf _ := AddMonoidHom.id (ZMod 2)
  res_refl _ := rfl
  res_trans _ _ := rfl
  res_comp_fromInf _ := rfl

/-- **Sharpness witness separating stabilization depth from vanishing depth:** on
`infiniteBarModule`, `torsionDepth = 0` while `vanishingDepth = ⊤`, and the exact row
$0 \to \mathbb{Z}/2\mathbb{Z} \xrightarrow{\mathrm{id}} \mathbb{Z}/2\mathbb{Z} \xrightarrow{0} 0$
violates `nonvanishing_kronecker_of_hasTorsionDepthBound` when `hglob_zero` is omitted! -/
theorem torsionDepth_infiniteBarModule_lt_vanishingDepth :
    infiniteBarModule.torsionDepth = 0 ∧
      infiniteBarModule.vanishingDepth = ⊤ ∧
      ∃ (f : ∀ τ : ℝ, infiniteBarModule.obj τ →+ infiniteBarModule.obj τ)
        (g : ∀ τ : ℝ, infiniteBarModule.obj τ →+ Unit)
        (α : infiniteBarModule.infObj),
        (∀ τ : ℝ, (g τ).ker ≤ (f τ).range) ∧
        infiniteBarModule.fromInf 0 α ≠ 0 ∧
        g 0 (infiniteBarModule.fromInf 0 α) = 0 := by
  have htor0 : infiniteBarModule.torsionDepth = 0 := by
    have h0 : infiniteBarModule.HasTorsionDepthBound 0 :=
      ⟨le_refl 0, fun _ ↦ rfl⟩
    exact nonpos_iff_eq_zero.mp
      (by simpa using infiniteBarModule.torsionDepth_le_of_hasTorsionDepthBound h0)
  have h1_ne : infiniteBarModule.fromInf 0 (1 : ZMod 2) ≠ 0 := by
    change (1 : ZMod 2) ≠ 0
    exact one_ne_zero
  have hvan_top : infiniteBarModule.vanishingDepth = ⊤ :=
    infiniteBarModule.vanishingDepth_eq_top_of_fromInf_ne_zero h1_ne
  refine ⟨htor0, hvan_top, fun _ ↦ AddMonoidHom.id (ZMod 2), fun _ ↦ 0, (1 : ZMod 2), ?_,
    h1_ne, rfl⟩
  intro _ x _
  exact ⟨x, rfl⟩

end Witnesses

end TauCeti.Floer
