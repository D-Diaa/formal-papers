module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.EndoscopicEmbeddings
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.TwistedNormMap
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Twisted Endoscopy for $(\mathrm{Res}_{E/F}\mathrm{GL}_n, \theta, \omega)$

This module develops dual-side twisted endoscopic data and explicit $L$-embeddings for
$(\mathrm{Res}_{E/F}\mathrm{GL}_n, \theta, \omega_{E/F})$ covering both sign choices
$\kappa \in \{1, \omega_{E/F}\}$ under standard Lean axioms, building on `EndoscopicEmbeddings`
and `TwistedNormMap`:

1. **Dual group, Galois action, and pinned involution** (`weilResDualGaloisAction`,
   `ResDualGroup`, `ResLGroup`, `weilResDualTheta`): acts on
   $\widehat{R} = \mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$, satisfies
   involutivity, commutes with the Galois action, and preserves
   $(B_n \times B_n, T_n \times T_n, \{u_{\alpha_i}(t)\})$.
2. **Twisted endoscopic data and sign inequivalence** (`resUnitaryEmbed`, `resProdUnitaryEmbed`,
   `resProdUnitaryEmbedReindex`, `TwistedEndoscopicTriple`, `simpleResTwistedDatum`,
   `prodResTwistedDatum`, `not_thetaConj_simpleRes_s_pos_neg`): enforces exact twisted centralizer
   equality $\{g \mid s \widehat{\theta}(g) s^{-1} = g\} =
   \mathrm{im}(\mathrm{resProdUnitaryEmbedReindex})$
   and proves $(1, 1)$ and $(1, -1)$ are not $\widehat{\theta}$-conjugate modulo $(z, z)$ for $1 \le
   n$.
3. **Twisted endoscopic $L$-embeddings for both $\kappa \in \{1, \omega_{E/F}\}$**
   (`unitaryToResCocycle`, `isCrossedCocycle_unitaryToResCocycle_iff`, `unitaryToResLHom`,
   `unitaryToResEmbedding`, `twistedEndoscopic_unitaryToResEmbedding`, and product counterparts
   `prodUnitaryToRes*`), plus the concrete witness `weilRestrictionEndoscopy_kappa_witness` over
   $\Gamma = \mathbb{Z}/2\mathbb{Z}$ and $W = \mathbb{Z}/4\mathbb{Z}$.
-/

public section

open Matrix
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 0. Private Algebraic and Scalar Helpers -/

section Helpers

private lemma gl_smul_mul {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (g h : GL (Fin n) R) :
    (u • g) * h = u • (g * h) := Units.ext (by simp [Units.val_smul, smul_mul_assoc])

private lemma gl_mul_smul {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (g h : GL (Fin n) R) :
    g * (u • h) = u • (g * h) := Units.ext (by simp [Units.val_smul, mul_smul_comm])

private lemma gl_smul_mul_smul {R : Type*} [CommRing R] {n : ℕ} (u v : Rˣ) (g h : GL (Fin n) R) :
    (u • g) * (v • h) = (u * v) • (g * h) := by rw [gl_smul_mul, gl_mul_smul, smul_smul]

private lemma units_map_intCast_inv (u : ℤˣ) :
    (Units.map (Int.castRingHom ℂ).toMonoidHom u)⁻¹ =
      Units.map (Int.castRingHom ℂ).toMonoidHom u := by
  have hu : u⁻¹ = u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  rw [← map_inv, hu]

private lemma units_map_intCast_mul_self (u : ℤˣ) :
    Units.map (Int.castRingHom ℂ).toMonoidHom u *
      Units.map (Int.castRingHom ℂ).toMonoidHom u = 1 := by
  have hu : u * u = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  rw [← map_mul, hu, map_one]

private lemma units_map_intCast_neg_one :
    Units.map (Int.castRingHom ℂ).toMonoidHom (-1) = (-1 : ℂˣ) := Units.ext (by simp)

private lemma ker_mem_of_not_mem_mul_inv {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1) {w : W}
    (hw : w ∉ (χ.comp π).ker) : w * w₀⁻¹ ∈ (χ.comp π).ker := by
  have h1 : χ (π w₀) = -1 := (Int.units_eq_one_or (χ (π w₀))).resolve_left hw₀
  have h2 : χ (π w) = -1 :=
    (Int.units_eq_one_or (χ (π w))).resolve_left (by simpa [MonoidHom.mem_ker] using hw)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_inv, map_mul, map_inv, h2, h1]
  decide

private lemma scalar_gl_inj_iff (n : ℕ) (a b : ℂˣ) :
    a • (1 : GL (Fin n) ℂ) = b • (1 : GL (Fin n) ℂ) ↔ (1 ≤ n → a = b) := by
  refine ⟨fun heq hn ↦ ?_, fun h ↦ ?_⟩
  · have he := congrFun (congrFun
      (congrArg (fun x : GL (Fin n) ℂ ↦ (x : Matrix (Fin n) (Fin n) ℂ)) heq) ⟨0, hn⟩) ⟨0, hn⟩
    rw [gl_smul_one_apply, gl_smul_one_apply, ite_eq_left rfl, ite_eq_left rfl] at he
    exact Units.ext he
  · refine (Nat.eq_zero_or_pos n).elim (fun h₀ ↦ by subst h₀; apply Subsingleton.elim) fun hn ↦ ?_
    rw [h hn]

private lemma prod_smul_eq_mk {n : ℕ} (u : ℂˣ) (g : GL (Fin n) ℂ × GL (Fin n) ℂ) :
    u • g = (u • g.1, u • g.2) := rfl

private lemma prod_swap_mul {G : Type*} [Mul G] (a b : G × G) : (a * b).swap = a.swap * b.swap :=
    rfl

private lemma gl_smul_one_comm {n : ℕ} (u : ℂˣ) (g : GL (Fin n) ℂ) :
    (u • (1 : GL (Fin n) ℂ)) * g = g * (u • (1 : GL (Fin n) ℂ)) := by
  rw [gl_smul_mul, gl_mul_smul, one_mul, mul_one]

private lemma gl_smul_one_inv {n : ℕ} (u : ℂˣ) :
    (u • (1 : GL (Fin n) ℂ))⁻¹ = u⁻¹ • (1 : GL (Fin n) ℂ) := Units.ext (by simp [Units.val_smul])

end Helpers

/-! ### 1. Dual Group, Galois Action, and Pinned Outer Involution $\widehat{\theta}$ -/

section DualGroupAndTheta

/-- Dual Galois action of $\Gamma$ (via a quadratic character $\chi : \Gamma \to \mathbb{Z}^\times$)
on $\widehat{R} = \mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$: trivial when
$\chi(\gamma) = 1$, and swapping $(g_1, g_2) \mapsto (g_2, g_1)$ when $\chi(\gamma) \ne 1$. -/
noncomputable def weilResDualGaloisAction (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ) :
    Γ →* MulAut (GL (Fin n) ℂ × GL (Fin n) ℂ) where
  toFun γ := by
    classical exact if χ γ = 1 then 1 else
      ⟨⟨Prod.swap, Prod.swap, Prod.swap_swap, Prod.swap_swap⟩, fun _ _ ↦ rfl⟩
  map_one' := by classical simp
  map_mul' γ₁ γ₂ := by
    classical
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (χ γ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (χ γ₂) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2, hne]
    · simp [h1, h2, hne]
    · have hmul : χ (γ₁ * γ₂) = 1 := by rw [map_mul, h1, h2]; decide
      simp only [hmul, ↓reduceIte, h1, hne, h2]
      exact MulEquiv.ext fun g ↦ by simp [MulAut.one_apply, MulAut.mul_apply]

/-- Evaluation of `weilResDualGaloisAction` on $\ker(\chi)$. -/
@[simp, grind =]
theorem weilResDualGaloisAction_apply_of_eq_one {Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ} (n : ℕ)
    {γ : Γ} (hγ : χ γ = 1) (g : GL (Fin n) ℂ × GL (Fin n) ℂ) :
    weilResDualGaloisAction Γ χ n γ g = g := by classical simp [weilResDualGaloisAction, hγ]

/-- Evaluation of `weilResDualGaloisAction` outside $\ker(\chi)$: swaps the two factors. -/
@[simp, grind =]
theorem weilResDualGaloisAction_apply_of_ne_one {Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ} (n : ℕ)
    {γ : Γ} (hγ : χ γ ≠ 1) (g : GL (Fin n) ℂ × GL (Fin n) ℂ) :
    weilResDualGaloisAction Γ χ n γ g = g.swap := by classical simp [weilResDualGaloisAction, hγ]

/-- Dual group $\widehat{R} = \mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ of
$\mathrm{Res}_{E/F}\mathrm{GL}_n$. -/
abbrev ResDualGroup (n : ℕ) : Type := GL (Fin n) ℂ × GL (Fin n) ℂ

/-- Langlands dual group ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n) =
(\mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})) \rtimes \Gamma$. -/
abbrev ResLGroup (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ) : Type _ :=
  (GL (Fin n) ℂ × GL (Fin n) ℂ) ⋊[weilResDualGaloisAction Γ χ n] Γ

/-- Dual outer automorphism $\widehat{\theta}$ on $\widehat{R} = \mathrm{GL}_n(\mathbb{C}) \times
\mathrm{GL}_n(\mathbb{C})$ sending $(g_1, g_2) \mapsto (\theta(g_2), \theta(g_1))$. -/
def weilResDualTheta (n : ℕ) : MulAut (GL (Fin n) ℂ × GL (Fin n) ℂ) where
  toFun g := (pinnedTheta (RingHom.id ℂ) n g.2, pinnedTheta (RingHom.id ℂ) n g.1)
  invFun g := (pinnedTheta (RingHom.id ℂ) n g.2, pinnedTheta (RingHom.id ℂ) n g.1)
  left_inv g := Prod.ext (pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g.1)
    (pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g.2)
  right_inv g := Prod.ext (pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g.1)
    (pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g.2)
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- Evaluation formula for `weilResDualTheta`. -/
@[simp, grind =]
theorem weilResDualTheta_apply (n : ℕ) (g : GL (Fin n) ℂ × GL (Fin n) ℂ) :
    weilResDualTheta n g =
      (pinnedTheta (RingHom.id ℂ) n g.2, pinnedTheta (RingHom.id ℂ) n g.1) := by
  unfold weilResDualTheta; rfl

/-- Inverse of `weilResDualTheta` equals itself. -/
@[simp, grind =]
theorem weilResDualTheta_symm (n : ℕ) : (weilResDualTheta n).symm = weilResDualTheta n :=
  MulEquiv.ext fun _ ↦ rfl

/-- `weilResDualTheta n` is an involution: $\widehat{\theta}(\widehat{\theta}(g)) = g$. -/
theorem weilResDualTheta_involutive (n : ℕ) : Function.Involutive (weilResDualTheta n) :=
  fun g ↦ (weilResDualTheta n).left_inv g

/-- `weilResDualTheta n` commutes with `weilResDualGaloisAction Γ χ n`. -/
theorem weilResDualTheta_comm_galoisAction {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ)
    (γ : Γ) (g : GL (Fin n) ℂ × GL (Fin n) ℂ) :
    weilResDualTheta n (weilResDualGaloisAction Γ χ n γ g) =
      weilResDualGaloisAction Γ χ n γ (weilResDualTheta n g) := by
  by_cases hγ : χ γ = 1 <;> simp [hγ]

/-- `weilResDualTheta n` preserves the product pinning
$(B_n \times B_n, T_n \times T_n, \{u_{\alpha_i}(t)\})$ of $\widehat{R} =
\mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
theorem weilResDualTheta_preserves_pinning (n : ℕ) :
    (∀ g₁ g₂ : GL (Fin n) ℂ,
      ((weilResDualTheta n (g₁, g₂)).1 ∈ upperBorelSubgroup ℂ n ∧
        (weilResDualTheta n (g₁, g₂)).2 ∈ upperBorelSubgroup ℂ n) ↔
      (g₁ ∈ upperBorelSubgroup ℂ n ∧ g₂ ∈ upperBorelSubgroup ℂ n)) ∧
    (∀ g₁ g₂ : GL (Fin n) ℂ,
      ((weilResDualTheta n (g₁, g₂)).1 ∈ diagTorusSubgroup ℂ n ∧
        (weilResDualTheta n (g₁, g₂)).2 ∈ diagTorusSubgroup ℂ n) ↔
      (g₁ ∈ diagTorusSubgroup ℂ n ∧ g₂ ∈ diagTorusSubgroup ℂ n)) ∧
    (∀ (i₁ i₂ : Fin (n - 1)) (t₁ t₂ : ℂ),
      weilResDualTheta n
          (simpleRootUnipotent ℂ n i₁ t₁, simpleRootUnipotent ℂ n i₂ t₂) =
        (simpleRootUnipotent ℂ n (Fin.rev i₂) t₂,
         simpleRootUnipotent ℂ n (Fin.rev i₁) t₁)) := by
  refine ⟨fun g₁ g₂ ↦ ?_, fun g₁ g₂ ↦ ?_, fun i₁ i₂ t₁ t₂ ↦ ?_⟩
  · simp only [weilResDualTheta_apply,
      pinnedTheta_mem_upperBorelSubgroup_iff (σ := RingHom.id ℂ) (fun _ ↦ rfl)]; exact and_comm
  · simp only [weilResDualTheta_apply,
      pinnedTheta_mem_diagTorusSubgroup_iff (σ := RingHom.id ℂ) (fun _ ↦ rfl)]; exact and_comm
  · simp only [weilResDualTheta_apply, pinnedTheta_simpleRootUnipotent, RingHom.id_apply]

end DualGroupAndTheta

/-! ### 2. Twisted Endoscopic Data Structure and Sign Inequivalence -/

section TwistedDatum

/-- Diagonal twisted-fixed embedding $\widehat{U_{E/F}(n)} = \mathrm{GL}_n(\mathbb{C})
\hookrightarrow \widehat{R}$ sending $g \mapsto (\theta(g), g)$. -/
def resUnitaryEmbed (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ × GL (Fin n) ℂ where
  toFun g := (pinnedTheta (RingHom.id ℂ) n g, g)
  map_one' := by simp
  map_mul' a b := by simp

/-- Evaluation formula for `resUnitaryEmbed`. -/
@[simp, grind =]
theorem resUnitaryEmbed_apply (n : ℕ) (g : GL (Fin n) ℂ) :
    resUnitaryEmbed n g = (pinnedTheta (RingHom.id ℂ) n g, g) := by
  unfold resUnitaryEmbed; rfl

/-- Injectivity of `resUnitaryEmbed`. -/
theorem resUnitaryEmbed_injective (n : ℕ) : Function.Injective (resUnitaryEmbed n) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- `resUnitaryEmbed n` lands inside the $\widehat{\theta}$-fixed locus of $\widehat{R}$. -/
theorem weilResDualTheta_resUnitaryEmbed (n : ℕ) (g : GL (Fin n) ℂ) :
    weilResDualTheta n (resUnitaryEmbed n g) = resUnitaryEmbed n g := by
  simp [pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g]

/-- `resUnitaryEmbed n` intertwines `unitaryDualGaloisAction` with `weilResDualGaloisAction`. -/
theorem resUnitaryEmbed_intertwine_galoisAction {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ)
    (γ : Γ) (g : GL (Fin n) ℂ) :
    resUnitaryEmbed n (unitaryDualGaloisAction Γ χ n γ g) =
      weilResDualGaloisAction Γ χ n γ (resUnitaryEmbed n g) := by
  by_cases hγ : χ γ = 1
  · simp [hγ]
  · simp [hγ, pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g]

/-- Product endoscopic embedding $\mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})
\hookrightarrow \widehat{R}_{n_1 + n_2}$ sending $(g_1, g_2) \mapsto (\theta(\mathrm{diag}(g_1,
g_2)), \mathrm{diag}(g_1, g_2))$. -/
def resProdUnitaryEmbed (n₁ n₂ : ℕ) :
    GL (Fin n₁) ℂ × GL (Fin n₂) ℂ →* GL (Fin (n₁ + n₂)) ℂ × GL (Fin (n₁ + n₂)) ℂ :=
  (resUnitaryEmbed (n₁ + n₂)).comp (blockDiagGL ℂ n₁ n₂)

/-- Evaluation formula for `resProdUnitaryEmbed`. -/
@[simp, grind =]
theorem resProdUnitaryEmbed_apply (n₁ n₂ : ℕ) (g : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    resProdUnitaryEmbed n₁ n₂ g =
      (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (blockDiagGL ℂ n₁ n₂ g), blockDiagGL ℂ n₁ n₂ g) := by
  unfold resProdUnitaryEmbed; rfl

/-- Injectivity of `resProdUnitaryEmbed`. -/
theorem resProdUnitaryEmbed_injective (n₁ n₂ : ℕ) :
    Function.Injective (resProdUnitaryEmbed n₁ n₂) :=
  (resUnitaryEmbed_injective (n₁ + n₂)).comp (blockDiagGL_injective ℂ n₁ n₂)

/-- Reindexed product endoscopic embedding $\mathrm{GL}_{n_1}(\mathbb{C}) \times
\mathrm{GL}_{n_2}(\mathbb{C}) \hookrightarrow \widehat{R}_n$ along `hsum : n₁ + n₂ = n`. -/
def resProdUnitaryEmbedReindex {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    GL (Fin n₁) ℂ × GL (Fin n₂) ℂ →* GL (Fin n) ℂ × GL (Fin n) ℂ :=
  (resUnitaryEmbed n).comp
    ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum)).toMonoidHom.comp
      (blockDiagGL ℂ n₁ n₂))

/-- Evaluation formula for `resProdUnitaryEmbedReindex`. -/
@[simp, grind =]
theorem resProdUnitaryEmbedReindex_apply {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n)
    (g : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    resProdUnitaryEmbedReindex n₁ n₂ hsum g =
      (pinnedTheta (RingHom.id ℂ) n
          (Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (blockDiagGL ℂ n₁ n₂ g)),
       Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (blockDiagGL ℂ n₁ n₂ g)) := by
  unfold resProdUnitaryEmbedReindex; rfl

/-- Injectivity of `resProdUnitaryEmbedReindex`. -/
theorem resProdUnitaryEmbedReindex_injective {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    Function.Injective (resProdUnitaryEmbedReindex n₁ n₂ hsum) :=
  (resUnitaryEmbed_injective n).comp
    ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum)).injective.comp
      (blockDiagGL_injective ℂ n₁ n₂))

/-- Canonical structure for a **twisted endoscopic datum** for $(\mathrm{Res}_{E/F}\mathrm{GL}_n,
\theta, \omega)$, bundling the endoscopic group rank partition $(n_1, n_2)$, the semisimple
element $s \in \widehat{R}$, and the exact $\widehat{\theta}$-twisted centralizer equality. -/
structure TwistedEndoscopicTriple (n : ℕ) where
  /-- First unitary block rank $n_1$. -/
  n₁ : ℕ
  /-- Second unitary block rank $n_2$. -/
  n₂ : ℕ
  /-- Rank partition identity $n_1 + n_2 = n$. -/
  sum_eq : n₁ + n₂ = n
  /-- Twisted endoscopic semisimple element $s \in \mathrm{GL}_n(\mathbb{C}) \times
  \mathrm{GL}_n(\mathbb{C})$. -/
  s : GL (Fin n) ℂ × GL (Fin n) ℂ
  /-- Exact $\widehat{\theta}$-twisted centralizer equality
  $\{g \in \widehat{R} \mid s \widehat{\theta}(g) s^{-1} = g\} =
  \mathrm{im}(\mathrm{resProdUnitaryEmbedReindex})$. -/
  centralizer_eq :
    {g : GL (Fin n) ℂ × GL (Fin n) ℂ | s * weilResDualTheta n g * s⁻¹ = g} =
      (resProdUnitaryEmbedReindex n₁ n₂ sum_eq).range

@[ext]
theorem TwistedEndoscopicTriple.ext {n : ℕ} {t₁ t₂ : TwistedEndoscopicTriple n}
    (h₁ : t₁.n₁ = t₂.n₁) (h₂ : t₁.n₂ = t₂.n₂) (hs : t₁.s = t₂.s) : t₁ = t₂ := by
  rcases t₁ with ⟨n₁, n₂, sum_eq, s, hc⟩; rcases t₂ with ⟨n₁', n₂', sum_eq', s', hc'⟩
  dsimp only at h₁ h₂ hs; subst h₁; subst h₂; subst hs; rfl

/-- Simple twisted endoscopic datum for $U_{E/F}(n)$ corresponding to $(n, 0)$ with
$s = (1, \varepsilon I_n)$ for $\varepsilon \in \{1, -1\}$. -/
def simpleResTwistedDatum (n : ℕ) (ε : ℤˣ) : TwistedEndoscopicTriple n where
  n₁ := n; n₂ := 0; sum_eq := add_zero n
  s := (1, Units.map (Int.castRingHom ℂ).toMonoidHom ε • (1 : GL (Fin n) ℂ))
  centralizer_eq := by
    let εℂ : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom ε
    ext g; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, MonoidHom.mem_range,
      resProdUnitaryEmbedReindex_apply]
    have hθ_invol (y) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n y
    have hs_simp : (1, εℂ • (1 : GL (Fin n) ℂ)) * weilResDualTheta n g *
        (1, εℂ • (1 : GL (Fin n) ℂ))⁻¹ =
        (pinnedTheta (RingHom.id ℂ) n g.2, pinnedTheta (RingHom.id ℂ) n g.1) :=
      Prod.ext (by simp) (by simp [gl_smul_mul, gl_mul_smul])
    have hreindex : ∀ x : GL (Fin (n + 0)) ℂ,
        Matrix.GeneralLinearGroup.reindex ℂ (finCongr (add_zero n))
          (Matrix.GeneralLinearGroup.reindex ℂ (finCongr (add_zero n)).symm x) = x :=
      fun x ↦ Units.ext (by ext i j; simp)
    refine ⟨fun heq ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · rw [hs_simp] at heq
      have h1 : pinnedTheta (RingHom.id ℂ) n g.2 = g.1 := congrArg Prod.fst heq
      have hmem : Matrix.GeneralLinearGroup.reindex ℂ (finCongr (add_zero n)).symm g.2 ∈
          (blockDiagGL ℂ n 0).range := by
        rw [← commute_endoscopicSignMatrix_iff_mem_range n 0, endoscopicSignMatrix_eq_blockDiagGL,
          show ((-1 : ℂˣ) • (1 : GL (Fin 0) ℂ)) = 1 from Subsingleton.elim _ _,
          show ((1 : GL (Fin n) ℂ), (1 : GL (Fin 0) ℂ)) = 1 from rfl, map_one, mul_one, one_mul]
      obtain ⟨p, hp⟩ := hmem
      have hp' : Matrix.GeneralLinearGroup.reindex ℂ (finCongr (add_zero n))
          (blockDiagGL ℂ n 0 p) = g.2 := by rw [hp, hreindex]
      exact ⟨p, Prod.ext (by rw [hp', h1]) hp'⟩
    · rw [hs_simp]; obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp hp; dsimp only at hp1 hp2
      exact Prod.ext (by rw [← hp2, hp1]) (by rw [← hp1, hθ_invol, hp2])

/-- First rank component `.n₁` of `simpleResTwistedDatum n ε`. -/
@[simp, grind =] theorem simpleResTwistedDatum_n₁ (n : ℕ) (ε : ℤˣ) :
    (simpleResTwistedDatum n ε).n₁ = n := by unfold simpleResTwistedDatum; rfl

/-- Second rank component `.n₂` of `simpleResTwistedDatum n ε`. -/
@[simp, grind =] theorem simpleResTwistedDatum_n₂ (n : ℕ) (ε : ℤˣ) :
    (simpleResTwistedDatum n ε).n₂ = 0 := by unfold simpleResTwistedDatum; rfl

/-- Semisimple element `.s` of `simpleResTwistedDatum n ε`. -/
@[simp, grind =] theorem simpleResTwistedDatum_s (n : ℕ) (ε : ℤˣ) :
    (simpleResTwistedDatum n ε).s =
      (1, Units.map (Int.castRingHom ℂ).toMonoidHom ε • (1 : GL (Fin n) ℂ)) := by
  unfold simpleResTwistedDatum; rfl

/-- Product twisted endoscopic datum for $U_{E/F}(n_1) \times U_{E/F}(n_2)$ corresponding to
$n_1 + n_2 = n$ with $s = (1, s_{n_1, n_2})$. -/
def prodResTwistedDatum {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    TwistedEndoscopicTriple n where
  n₁ := n₁; n₂ := n₂; sum_eq := hsum
  s := (1, Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (endoscopicSignMatrix n₁ n₂))
  centralizer_eq := by
    subst hsum; ext g; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, MonoidHom.mem_range,
      resProdUnitaryEmbedReindex_apply, finCongr_refl, Matrix.GeneralLinearGroup.reindex_refl,
      MulEquiv.refl_apply]
    have hθ_invol (y) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) (n₁ + n₂) y
    refine ⟨fun heq ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have h1 : pinnedTheta (RingHom.id ℂ) (n₁ + n₂) g.2 = g.1 := by
        simpa using congrArg Prod.fst heq
      have h2 : endoscopicSignMatrix n₁ n₂ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) g.1 *
          (endoscopicSignMatrix n₁ n₂)⁻¹ = g.2 := by simpa using congrArg Prod.snd heq
      rw [← h1, hθ_invol] at h2
      have hcomm : g.2 * endoscopicSignMatrix n₁ n₂ = endoscopicSignMatrix n₁ n₂ * g.2 := by
        calc g.2 * endoscopicSignMatrix n₁ n₂ = (endoscopicSignMatrix n₁ n₂ * g.2 *
              (endoscopicSignMatrix n₁ n₂)⁻¹) * endoscopicSignMatrix n₁ n₂ := by rw [h2]
          _ = endoscopicSignMatrix n₁ n₂ * g.2 := by group
      obtain ⟨p, hp⟩ := (commute_endoscopicSignMatrix_iff_mem_range n₁ n₂ g.2).mp hcomm
      exact ⟨p, Prod.ext (by rw [hp, h1]) hp⟩
    · obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp hp; dsimp only at hp1 hp2
      have hcomm : blockDiagGL ℂ n₁ n₂ p * endoscopicSignMatrix n₁ n₂ =
          endoscopicSignMatrix n₁ n₂ * blockDiagGL ℂ n₁ n₂ p := by
        rw [hp2]; exact (commute_endoscopicSignMatrix_iff_mem_range n₁ n₂ g.2).mpr ⟨p, hp2⟩
      ext1; · simp [← hp1, ← hp2]
      · simp only [Prod.snd_mul, Prod.snd_inv, weilResDualTheta_apply, ← hp1, ← hp2, hθ_invol]
        rw [← hcomm]; group

/-- First rank component `.n₁` of `prodResTwistedDatum n₁ n₂ hsum`. -/
@[simp, grind =] theorem prodResTwistedDatum_n₁ {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (prodResTwistedDatum n₁ n₂ hsum).n₁ = n₁ := by unfold prodResTwistedDatum; rfl

/-- Second rank component `.n₂` of `prodResTwistedDatum n₁ n₂ hsum`. -/
@[simp, grind =] theorem prodResTwistedDatum_n₂ {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (prodResTwistedDatum n₁ n₂ hsum).n₂ = n₂ := by unfold prodResTwistedDatum; rfl

/-- Semisimple element `.s` of `prodResTwistedDatum n₁ n₂ hsum`. -/
@[simp, grind =] theorem prodResTwistedDatum_s {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (prodResTwistedDatum n₁ n₂ hsum).s =
      (1, Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (endoscopicSignMatrix n₁ n₂)) := by
  unfold prodResTwistedDatum; rfl

private lemma twisted_norm_thetaConj {n : ℕ} (g a b : GL (Fin n) ℂ × GL (Fin n) ℂ)
    (h : g * a * (weilResDualTheta n g)⁻¹ = b) :
    b.1 * pinnedTheta (RingHom.id ℂ) n b.2 =
      g.1 * (a.1 * pinnedTheta (RingHom.id ℂ) n a.2) * g.1⁻¹ := by
  have h1 : g.1 * a.1 * (pinnedTheta (RingHom.id ℂ) n g.2)⁻¹ = b.1 := congrArg Prod.fst h
  have h2 : g.2 * a.2 * (pinnedTheta (RingHom.id ℂ) n g.1)⁻¹ = b.2 := congrArg Prod.snd h
  have hθ2 : pinnedTheta (RingHom.id ℂ) n b.2 =
      pinnedTheta (RingHom.id ℂ) n g.2 * pinnedTheta (RingHom.id ℂ) n a.2 * g.1⁻¹ := by
    rw [← h2, map_mul, map_mul, map_inv,
      pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g.1]
  rw [← h1, hθ2]; group

/-- **Non-equivalence of simple endoscopic sign choices**: for $1 \le n$, the elements
$s_+ = (1, 1)$ and $s_- = (1, -1)$ in $\mathrm{GL}_n(\mathbb{C}) \times
\mathrm{GL}_n(\mathbb{C})$ are **not** $\widehat{\theta}$-conjugate modulo the diagonal center
$\{(z I_n, z I_n) \mid z \in \mathbb{C}^\times\}$. -/
theorem not_thetaConj_simpleRes_s_pos_neg {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (g : GL (Fin n) ℂ × GL (Fin n) ℂ) (z : ℂˣ),
      g * (simpleResTwistedDatum n 1).s * (weilResDualTheta n g)⁻¹ =
        (z • (1 : GL (Fin n) ℂ), z • (1 : GL (Fin n) ℂ)) * (simpleResTwistedDatum n (-1)).s := by
  rintro ⟨g, z, hz⟩; have hnorm := twisted_norm_thetaConj g _ _ hz
  have hs_pos : (simpleResTwistedDatum n 1).s = (1, 1) := by simp
  have hs_neg : (simpleResTwistedDatum n (-1)).s = (1, (-1 : ℂˣ) • (1 : GL (Fin n) ℂ)) := by simp
  rw [hs_pos, hs_neg] at hnorm
  simp only [Prod.fst_mul, Prod.snd_mul, mul_one, one_mul, map_one, gl_mul_smul, gl_smul_mul,
    smul_smul] at hnorm
  rw [pinnedTheta_scalar_one, smul_smul, _root_.mul_inv_rev,
    show ((-1 : ℂˣ))⁻¹ = (-1 : ℂˣ) from Units.ext (by simp), ← mul_assoc, mul_inv_cancel,
    one_mul, mul_inv_cancel] at hnorm
  have heq : (1 : ℂˣ) • (1 : GL (Fin n) ℂ) = (-1 : ℂˣ) • (1 : GL (Fin n) ℂ) := by
    simpa using hnorm.symm
  rw [scalar_gl_inj_iff] at heq; have hbad := congrArg Units.val (heq hn); norm_num at hbad

end TwistedDatum

/-! ### 3. Explicit Twisted Endoscopic $L$-Embeddings for Both $\kappa \in \{1, \omega_{E/F}\}$ -/

section SimpleLEmbedding

variable {W Γ : Type*} [Group W] [Group Γ]

/-- Explicit simple twisted endoscopic cocycle
$c_{\varepsilon, \kappa, \mu} : W \to \mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$
for $(n, 0)$, sending $v \in W_E$ to $(\mu(v) I_n, \mu(v)^{-1} I_n)$ and $v w_0$ to
$(\mu(v) I_n, \varepsilon \kappa(\pi(w_0)) \mu(v)^{-1} I_n)$. -/
noncomputable def unitaryToResCocycle (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ) (w : W) :
    GL (Fin n) ℂ × GL (Fin n) ℂ := by
  classical
  let sgn : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))
  exact if hw : w ∈ (χ.comp π).ker then
    (μ ⟨w, hw⟩ • (1 : GL (Fin n) ℂ), (μ ⟨w, hw⟩)⁻¹ • (1 : GL (Fin n) ℂ))
  else
    let v : (χ.comp π).ker := ⟨w * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    (μ v • (1 : GL (Fin n) ℂ), (sgn * (μ v)⁻¹) • (1 : GL (Fin n) ℂ))

/-- Evaluation of `unitaryToResCocycle` on $W_E = \ker(\chi \circ \pi)$. -/
@[simp, grind =]
theorem unitaryToResCocycle_mem (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ) (v : (χ.comp π).ker) :
    unitaryToResCocycle π χ κ n hw₀ ε μ (v : W) =
      (μ v • (1 : GL (Fin n) ℂ), (μ v)⁻¹ • (1 : GL (Fin n) ℂ)) := by
  classical
  simp [unitaryToResCocycle, v.2]

/-- Evaluation of `unitaryToResCocycle` on the nontrivial coset $v w_0$. -/
@[simp, grind =]
theorem unitaryToResCocycle_mul_w0 (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ) (v : (χ.comp π).ker) :
    unitaryToResCocycle π χ κ n hw₀ ε μ ((v : W) * w₀) =
      (μ v • (1 : GL (Fin n) ℂ),
       (Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀)) * (μ v)⁻¹) •
         (1 : GL (Fin n) ℂ)) := by
  classical
  have hv_mem : (v : W) * w₀ ∉ (χ.comp π).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_mul]
    have hv1 : χ (π (v : W)) = 1 := v.2
    rw [hv1, one_mul]; exact hw₀
  simp [unitaryToResCocycle, hv_mem]

/-- **Exact crossed-cocycle characterization for simple twisted endoscopy**:
`unitaryToResCocycle` is a crossed $1$-cocycle for `(weilResDualGaloisAction Γ χ n, π)` if and
only if (whenever $1 \le n$) $\mu$ is conjugate-inverse equivariant and
$\mu(w_0^2) = \varepsilon \kappa(\pi(w_0))$. -/
theorem isCrossedCocycle_unitaryToResCocycle_iff (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ)
    {w₀ : W} (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ) :
    SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction Γ χ n) π
        (unitaryToResCocycle π χ κ n hw₀ ε μ) ↔
      (1 ≤ n →
        (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
        μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
          Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) := by
  let c := unitaryToResCocycle π χ κ n hw₀ ε μ; let φ := weilResDualGaloisAction Γ χ n
  let sgn : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))
  let B : ℂˣ → ℂˣ → GL (Fin n) ℂ × GL (Fin n) ℂ := fun a b ↦ (a • 1, b • 1)
  have hB_mul : ∀ a₁ a₂ b₁ b₂, B a₁ a₂ * B b₁ b₂ = B (a₁ * b₁) (a₂ * b₂) := fun a₁ a₂ b₁ b₂ ↦
    Prod.ext (by rw [Prod.fst_mul, gl_smul_mul_smul, mul_one])
      (by rw [Prod.snd_mul, gl_smul_mul_smul, mul_one])
  have hB_inj : ∀ a₁ a₂ b₁ b₂, B a₁ a₂ = B b₁ b₂ ↔ (1 ≤ n → a₁ = b₁ ∧ a₂ = b₂) :=
    fun a₁ a₂ b₁ b₂ ↦ by
    rw [Prod.ext_iff, scalar_gl_inj_iff, scalar_gl_inj_iff]
    exact ⟨fun ⟨h1, h2⟩ hn ↦ ⟨h1 hn, h2 hn⟩, fun h ↦ ⟨fun hn ↦ (h hn).1, fun hn ↦ (h hn).2⟩⟩
  have hsgn_inv : sgn⁻¹ = sgn := units_map_intCast_inv (ε * κ (π w₀))
  have hc_w0 : c w₀ = B 1 sgn := by
    simpa only [OneMemClass.coe_one, one_mul, map_one, inv_one, mul_one] using
      unitaryToResCocycle_mul_w0 π χ κ n hw₀ ε μ 1
  refine ⟨fun hc hn ↦ ⟨fun v ↦ ?_, ?_⟩, fun hcond ↦ ?_⟩
  · let v' : (χ.comp π).ker := ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩
    have hstep : c (w₀ * (v : W)) = c w₀ * φ (π w₀) (c (v : W)) := hc.map_mul w₀ (v : W)
    dsimp only [c, φ] at hstep ⊢
    rw [show w₀ * (v : W) = (v' : W) * w₀ from by simp [v', mul_assoc], unitaryToResCocycle_mul_w0,
      weilResDualGaloisAction_apply_of_ne_one n hw₀, show unitaryToResCocycle π χ κ n hw₀ ε μ w₀ =
        B 1 sgn from hc_w0, unitaryToResCocycle_mem] at hstep
    change B (μ v') (sgn * (μ v')⁻¹) = B 1 sgn * B (μ v)⁻¹ (μ v) at hstep
    rw [hB_mul, hB_inj] at hstep; simpa only [one_mul] using (hstep hn).1
  · have hstep : c (w₀ * w₀) = c w₀ * φ (π w₀) (c w₀) := hc.map_mul w₀ w₀
    dsimp only [c, φ] at hstep ⊢
    rw [show w₀ * w₀ = ((⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ : (χ.comp π).ker) : W) from by simp [sq],
      unitaryToResCocycle_mem, weilResDualGaloisAction_apply_of_ne_one n hw₀,
      show unitaryToResCocycle π χ κ n hw₀ ε μ w₀ = B 1 sgn from hc_w0] at hstep
    change B (μ _) (μ _)⁻¹ = B 1 sgn * B sgn 1 at hstep
    rw [hB_mul, hB_inj] at hstep; simpa only [one_mul] using (hstep hn).1
  · rw [SemidirectProduct.isCrossedCocycle_iff]; intro x y
    rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Subsingleton.elim _ _
    · obtain ⟨hconj, hsq⟩ := hcond hn
      by_cases hx : x ∈ (χ.comp π).ker <;> by_cases hy : y ∈ (χ.comp π).ker
      · let vx : (χ.comp π).ker := ⟨x, hx⟩; let vy : (χ.comp π).ker := ⟨y, hy⟩
        have hπx : χ (π x) = 1 := hx
        rw [show x * y = ((vx * vy : (χ.comp π).ker) : W) from rfl, unitaryToResCocycle_mem,
          weilResDualGaloisAction_apply_of_eq_one n hπx, show x = (vx : W) from rfl,
          show y = (vy : W) from rfl, unitaryToResCocycle_mem, unitaryToResCocycle_mem]
        change B (μ (vx * vy)) (μ (vx * vy))⁻¹ = B (μ vx) (μ vx)⁻¹ * B (μ vy) (μ vy)⁻¹
        rw [hB_mul, map_mul, mul_inv]
      · let vx : (χ.comp π).ker := ⟨x, hx⟩
        let vy : (χ.comp π).ker := ⟨y * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hy⟩
        have hπx : χ (π x) = 1 := hx
        rw [show x * y = ((vx * vy : (χ.comp π).ker) : W) * w₀ from by simp [vx, vy, mul_assoc],
          unitaryToResCocycle_mul_w0, weilResDualGaloisAction_apply_of_eq_one n hπx,
          show x = (vx : W) from rfl, unitaryToResCocycle_mem,
          show y = (vy : W) * w₀ from by simp [vy], unitaryToResCocycle_mul_w0]
        change B (μ (vx * vy)) (sgn * (μ (vx * vy))⁻¹) =
          B (μ vx) (μ vx)⁻¹ * B (μ vy) (sgn * (μ vy)⁻¹)
        rw [hB_mul]; exact Prod.ext (congrArg (· • (1 : GL (Fin n) ℂ)) (map_mul μ vx vy))
          (congrArg (· • (1 : GL (Fin n) ℂ)) (by rw [map_mul, mul_inv]; ac_rfl))
      · let vx : (χ.comp π).ker := ⟨x * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
        let vy : (χ.comp π).ker := ⟨y, hy⟩
        let vy' : (χ.comp π).ker := ⟨w₀ * (vy : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ vy⟩
        have hπx : χ (π x) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
        rw [show x * y =
          ((vx * vy' : (χ.comp π).ker) : W) * w₀ from by simp [vx, vy, vy', mul_assoc],
          unitaryToResCocycle_mul_w0, weilResDualGaloisAction_apply_of_ne_one n hπx,
          show x = (vx : W) * w₀ from by simp [vx], unitaryToResCocycle_mul_w0,
          show y = (vy : W) from rfl, unitaryToResCocycle_mem]
        change B (μ (vx * vy')) (sgn * (μ (vx * vy'))⁻¹) =
          B (μ vx) (sgn * (μ vx)⁻¹) * B (μ vy)⁻¹ (μ vy)
        rw [hB_mul]; exact Prod.ext (congrArg (· • (1 : GL (Fin n) ℂ)) (by rw [map_mul, hconj vy]))
          (congrArg (· • (1 : GL (Fin n) ℂ)) (by rw [map_mul, mul_inv, hconj vy, inv_inv]; ac_rfl))
      · let vx : (χ.comp π).ker := ⟨x * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
        let vy : (χ.comp π).ker := ⟨y * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hy⟩
        let vy' : (χ.comp π).ker := ⟨w₀ * (vy : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ vy⟩
        let w0sq : (χ.comp π).ker := ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩
        have hπx : χ (π x) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
        rw [show x * y = ((vx * vy' * w0sq : (χ.comp π).ker) : W) from by
            simp [vx, vy, vy', w0sq, sq, mul_assoc], unitaryToResCocycle_mem,
          weilResDualGaloisAction_apply_of_ne_one n hπx, show x = (vx : W) * w₀ from by simp [vx],
          unitaryToResCocycle_mul_w0, show y =
            (vy : W) * w₀ from by simp [vy], unitaryToResCocycle_mul_w0]
        change B (μ (vx * vy' * w0sq)) (μ (vx * vy' * w0sq))⁻¹ =
          B (μ vx) (sgn * (μ vx)⁻¹) * B (sgn * (μ vy)⁻¹) (μ vy)
        rw [hB_mul]; exact Prod.ext (congrArg (· • (1 : GL (Fin n) ℂ))
            (by rw [map_mul, map_mul, hconj vy, hsq]; dsimp only [sgn]; ac_rfl))
          (congrArg (· • (1 : GL (Fin n) ℂ)) (by
            rw [map_mul, map_mul, mul_inv, mul_inv, hconj vy, inv_inv, hsq, hsgn_inv]
            dsimp only [sgn]; ac_rfl))

/-- Simple twisted endoscopic $L$-homomorphism $W \to {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)$
over $\pi$ induced by `unitaryToResCocycle`. -/
noncomputable def unitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) :
    W →* ResLGroup Γ χ n :=
  SemidirectProduct.lHomOfCocycle
    ((isCrossedCocycle_unitaryToResCocycle_iff π χ κ n hw₀ ε μ).mpr hμ)

/-- `unitaryToResLHom` is an `L`-homomorphism over $\pi$. -/
theorem isLHom_unitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) :
    SemidirectProduct.IsLHom π (unitaryToResLHom π χ κ n hw₀ ε μ hμ) :=
  SemidirectProduct.isLHom_lHomOfCocycle _

/-- Left component of `unitaryToResLHom` equals `unitaryToResCocycle`. -/
@[simp, grind =]
theorem left_unitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) (w : W) :
    (unitaryToResLHom π χ κ n hw₀ ε μ hμ w).left = unitaryToResCocycle π χ κ n hw₀ ε μ w := by
  unfold unitaryToResLHom; exact SemidirectProduct.left_lHomOfCocycle _ w

/-- Right projection of `unitaryToResLHom` equals `π w`. -/
@[simp, grind =]
theorem right_unitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) (w : W) :
    (unitaryToResLHom π χ κ n hw₀ ε μ hμ w).right = π w := by
  unfold unitaryToResLHom; exact SemidirectProduct.right_lHomOfCocycle _ w

private lemma unitaryToResCocycle_central_comm (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ) (w : W)
    (h : GL (Fin n) ℂ × GL (Fin n) ℂ) :
    h * unitaryToResCocycle π χ κ n hw₀ ε μ w = unitaryToResCocycle π χ κ n hw₀ ε μ w * h := by
  by_cases hw : w ∈ (χ.comp π).ker
  · let v : (χ.comp π).ker := ⟨w, hw⟩
    rw [show w = (v : W) from rfl, unitaryToResCocycle_mem]
    exact Prod.ext (gl_smul_one_comm _ _).symm (gl_smul_one_comm _ _).symm
  · let v : (χ.comp π).ker := ⟨w * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    rw [show w = (v : W) * w₀ from by simp [v], unitaryToResCocycle_mul_w0]
    exact Prod.ext (gl_smul_one_comm _ _).symm (gl_smul_one_comm _ _).symm

/-- Full simple twisted endoscopic $L$-embedding
${}^L U_{E/F}(n)_W = \mathrm{GL}_n(\mathbb{C}) \rtimes W \to {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)$
extending `resUnitaryEmbed n` and restricting to `unitaryToResLHom` on $1 \rtimes W$. -/
noncomputable def unitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) :
    GL (Fin n) ℂ ⋊[(unitaryDualGaloisAction Γ χ n).comp π] W →* ResLGroup Γ χ n where
  toFun x := ⟨resUnitaryEmbed n x.left * unitaryToResCocycle π χ κ n hw₀ ε μ x.right, π x.right⟩
  map_one' := by
    have hc := (isCrossedCocycle_unitaryToResCocycle_iff π χ κ n hw₀ ε μ).mpr hμ
    apply SemidirectProduct.ext <;> simp [hc.map_one]
  map_mul' x y := by
    have hc := (isCrossedCocycle_unitaryToResCocycle_iff π χ κ n hw₀ ε μ).mpr hμ
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, MonoidHom.comp_apply,
        map_mul, resUnitaryEmbed_intertwine_galoisAction]
      rw [hc.map_mul x.right y.right, mul_assoc (resUnitaryEmbed n x.left),
        ← mul_assoc (weilResDualGaloisAction Γ χ n (π x.right) (resUnitaryEmbed n y.left)),
        unitaryToResCocycle_central_comm]
      group
    · simp

/-- Left component of `unitaryToResEmbedding`. -/
@[simp, grind =]
theorem left_unitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀)))
    (x : GL (Fin n) ℂ ⋊[(unitaryDualGaloisAction Γ χ n).comp π] W) :
    (unitaryToResEmbedding π χ κ n hw₀ ε μ hμ x).left =
      resUnitaryEmbed n x.left * unitaryToResCocycle π χ κ n hw₀ ε μ x.right := by
  unfold unitaryToResEmbedding; rfl

/-- Restriction of `unitaryToResEmbedding` to the dual identity component `inl`. -/
@[simp, grind =]
theorem unitaryToResEmbedding_inl (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) (g : GL (Fin n) ℂ) :
    unitaryToResEmbedding π χ κ n hw₀ ε μ hμ (SemidirectProduct.inl g) =
      SemidirectProduct.inl (resUnitaryEmbed n g) := by
  unfold unitaryToResEmbedding
  have hc := (isCrossedCocycle_unitaryToResCocycle_iff π χ κ n hw₀ ε μ).mpr hμ
  apply SemidirectProduct.ext <;> simp [hc.map_one]

/-- Restriction of `unitaryToResEmbedding` to the Weil section `inr`. -/
@[simp, grind =]
theorem unitaryToResEmbedding_inr (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) (w : W) :
    unitaryToResEmbedding π χ κ n hw₀ ε μ hμ (SemidirectProduct.inr w) =
      unitaryToResLHom π χ κ n hw₀ ε μ hμ w := by
  unfold unitaryToResLHom unitaryToResEmbedding; apply SemidirectProduct.ext <;> simp

/-- `unitaryToResEmbedding` is an `L`-homomorphism over `π.comp SemidirectProduct.rightHom`. -/
theorem isLHom_unitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ) (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀))) :
    SemidirectProduct.IsLHom (π.comp SemidirectProduct.rightHom)
      (unitaryToResEmbedding π χ κ n hw₀ ε μ hμ) := by
  rw [SemidirectProduct.isLHom_iff]; intro x; rfl

/-- **Exact Kottwitz–Shelstad twisted endoscopic identity for simple $U_{E/F}(n)$**:
whenever $\kappa : \Gamma \to \mathbb{Z}^\times$ is trivial on $\ker(\chi)$ (in particular for
$\kappa = 1$ and $\kappa = \chi$), the embedding $\xi = \mathrm{unitaryToResEmbedding}$ satisfies
$s \widehat{\theta}(\xi(x)_{\mathrm{left}}) \varphi_R(\pi(x_{\mathrm{right}}))(s^{-1}) =
\kappa(\pi(x_{\mathrm{right}})) \cdot \xi(x)_{\mathrm{left}}$ for $s = (1, \varepsilon I_n)$. -/
theorem twistedEndoscopic_unitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ)
    (hκ : ∀ γ : Γ, χ γ = 1 → κ γ = 1) (n : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1) (ε : ℤˣ)
    (μ : (χ.comp π).ker →* ℂˣ)
    (hμ : 1 ≤ n →
      (∀ v : (χ.comp π).ker, μ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ v)⁻¹) ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (ε * κ (π w₀)))
    (x : GL (Fin n) ℂ ⋊[(unitaryDualGaloisAction Γ χ n).comp π] W) :
    (simpleResTwistedDatum n ε).s *
        weilResDualTheta n (unitaryToResEmbedding π χ κ n hw₀ ε μ hμ x).left *
        weilResDualGaloisAction Γ χ n (π x.right) (simpleResTwistedDatum n ε).s⁻¹ =
      Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π x.right)) •
        (unitaryToResEmbedding π χ κ n hw₀ ε μ hμ x).left := by
  have hε_inv := units_map_intCast_inv ε; have hκ₀_inv := units_map_intCast_inv (κ (π w₀))
  have hε_sq := units_map_intCast_mul_self ε; have hκ₀_sq := units_map_intCast_mul_self (κ (π w₀))
  have hθ_smul := pinnedTheta_scalar_one n
  rw [left_unitaryToResEmbedding, map_mul, weilResDualTheta_resUnitaryEmbed,
    simpleResTwistedDatum_s]
  by_cases hw : x.right ∈ (χ.comp π).ker
  · let v : (χ.comp π).ker := ⟨x.right, hw⟩
    have hπx : χ (π x.right) = 1 := hw
    rw [weilResDualGaloisAction_apply_of_eq_one n hπx, hκ (π x.right) hπx, map_one, one_smul,
      show x.right = (v : W) from rfl, unitaryToResCocycle_mem]
    ext1
    · simp [hθ_smul]
    · simp only [weilResDualTheta_apply, Prod.snd_mul, Prod.snd_inv, resUnitaryEmbed_apply,
        hθ_smul, inv_inv, gl_smul_one_inv, gl_mul_smul, gl_smul_mul, smul_smul, one_mul, mul_one]
      congr 1; rw [hε_inv, mul_comm (μ v)⁻¹, ← mul_assoc, hε_sq, one_mul]
  · let v : (χ.comp π).ker := ⟨x.right * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    have hπx : χ (π x.right) ≠ 1 := by simpa [MonoidHom.mem_ker] using hw
    have hκx : κ (π x.right) = κ (π w₀) := by
      rw [show x.right = (v : W) * w₀ from by simp [v], map_mul, map_mul, hκ _ v.2, one_mul]
    rw [weilResDualGaloisAction_apply_of_ne_one n hπx, hκx,
      show x.right = (v : W) * w₀ from by simp [v], unitaryToResCocycle_mul_w0, prod_smul_eq_mk]
    ext1
    · simp only [weilResDualTheta_apply, Prod.fst_mul, Prod.fst_swap, Prod.snd_inv,
        resUnitaryEmbed_apply, one_mul, hθ_smul, gl_smul_one_inv, gl_mul_smul, smul_smul, mul_one]
      congr 1; rw [map_mul, mul_inv, mul_inv, inv_inv, hε_inv, hκ₀_inv, ← mul_assoc, ← mul_assoc,
        hε_sq, one_mul, mul_comm (Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀))) (μ v)]
    · simp only [weilResDualTheta_apply, Prod.snd_mul, Prod.snd_swap, Prod.fst_inv, inv_one,
        resUnitaryEmbed_apply, mul_one, one_mul, hθ_smul, gl_mul_smul, gl_smul_mul, smul_smul]
      congr 1
      have h1 : Units.map (Int.castRingHom ℂ).toMonoidHom ε =
          Units.map (Int.castRingHom ℂ).toMonoidHom ε *
            (Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) *
              Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀))) := by rw [hκ₀_sq, mul_one]
      rw [map_mul]; conv_lhs => rw [h1]
      ac_rfl

end SimpleLEmbedding

/-! ### 4. Product Twisted Endoscopic $L$-Embeddings for $(n_1, n_2)$ -/

section ProdLEmbedding

variable {W Γ : Type*} [Group W] [Group Γ]

private def prodTwistD (n₁ n₂ : ℕ) (a b : ℂˣ) : GL (Fin (n₁ + n₂)) ℂ :=
  blockDiagGL ℂ n₁ n₂ (a • 1, b • 1)

private def prodTwistE (n₁ n₂ : ℕ) (a b : ℂˣ) : GL (Fin (n₁ + n₂)) ℂ × GL (Fin (n₁ + n₂)) ℂ :=
  (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (prodTwistD n₁ n₂ a b), prodTwistD n₁ n₂ a b)

private lemma prodTwistD_mul (n₁ n₂ : ℕ) (a₁ b₁ a₂ b₂ : ℂˣ) :
    prodTwistD n₁ n₂ a₁ b₁ * prodTwistD n₁ n₂ a₂ b₂ = prodTwistD n₁ n₂ (a₁ * a₂) (b₁ * b₂) := by
  dsimp only [prodTwistD]; rw [← map_mul]; congr 1
  exact Prod.ext (by rw [Prod.fst_mul, gl_smul_mul_smul, mul_one])
    (by rw [Prod.snd_mul, gl_smul_mul_smul, mul_one])

private lemma prodTwistE_mul (n₁ n₂ : ℕ) (a₁ b₁ a₂ b₂ : ℂˣ) :
    prodTwistE n₁ n₂ a₁ b₁ * prodTwistE n₁ n₂ a₂ b₂ = prodTwistE n₁ n₂ (a₁ * a₂) (b₁ * b₂) := by
  dsimp only [prodTwistE]
  exact Prod.ext (by rw [Prod.fst_mul, ← map_mul, prodTwistD_mul]) (by rw [Prod.snd_mul,
    prodTwistD_mul])

private lemma prodTwistE_inj_iff (n₁ n₂ : ℕ) (a₁ b₁ a₂ b₂ : ℂˣ) :
    prodTwistE n₁ n₂ a₁ b₁ = prodTwistE n₁ n₂ a₂ b₂ ↔ (1 ≤ n₁ → a₁ = a₂) ∧ (1 ≤ n₂ → b₁ = b₂) :=
  ⟨fun h ↦ (scalar_blockDiagGL_inj_iff n₁ n₂ a₁ b₁ a₂ b₂).mp (congrArg Prod.snd h), fun h ↦ by
    have hd : prodTwistD n₁ n₂ a₁ b₁ = prodTwistD n₁ n₂ a₂ b₂ :=
      (scalar_blockDiagGL_inj_iff n₁ n₂ a₁ b₁ a₂ b₂).mpr h
    dsimp only [prodTwistE]; rw [hd]⟩

private lemma twisting_mul_pinnedTheta_prodTwistD (n₁ n₂ : ℕ) (a b : ℂˣ) :
    endoscopicTwistingElement n₁ n₂ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (prodTwistD n₁ n₂ a b) =
      prodTwistD n₁ n₂ a⁻¹ b⁻¹ * endoscopicTwistingElement n₁ n₂ := by
  have h := endoscopicTwistingElement_intertwine_blockDiagGL n₁ n₂ (a • (1 : GL (Fin n₁) ℂ))
    (b • (1 : GL (Fin n₂) ℂ))
  rw [pinnedTheta_scalar_one, pinnedTheta_scalar_one] at h; dsimp only [prodTwistD]
  calc endoscopicTwistingElement n₁ n₂ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
        (blockDiagGL ℂ n₁ n₂ (a • 1, b • 1))
      = (endoscopicTwistingElement n₁ n₂ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
          (blockDiagGL ℂ n₁ n₂ (a • 1, b • 1)) * (endoscopicTwistingElement n₁ n₂)⁻¹) *
          endoscopicTwistingElement n₁ n₂ := by group
    _ = blockDiagGL ℂ n₁ n₂ (a⁻¹ • 1, b⁻¹ • 1) * endoscopicTwistingElement n₁ n₂ := by rw [h]

private lemma pinnedTheta_twisting_mul_prodTwistD (n₁ n₂ : ℕ) (a b : ℂˣ) :
    pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂) * prodTwistD n₁ n₂ a b =
      pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (prodTwistD n₁ n₂ a⁻¹ b⁻¹) *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂) := by
  have hθ_invol (y) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) (n₁ + n₂) y
  simpa only [map_mul, hθ_invol] using congrArg (pinnedTheta (RingHom.id ℂ) (n₁ + n₂))
    (twisting_mul_pinnedTheta_prodTwistD n₁ n₂ a b)

private lemma prodTwist_t0_swap_mul (n₁ n₂ : ℕ) (k a b : ℂˣ) :
    (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
        (prodTwistD n₁ n₂ k (-k) * endoscopicTwistingElement n₁ n₂),
      endoscopicTwistingElement n₁ n₂) * (prodTwistE n₁ n₂ a b).swap =
      prodTwistE n₁ n₂ a⁻¹ b⁻¹ * (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
        (prodTwistD n₁ n₂ k (-k) * endoscopicTwistingElement n₁ n₂),
        endoscopicTwistingElement n₁ n₂) := by
  ext1
  · simp only [Prod.fst_mul, Prod.fst_swap, prodTwistE, map_mul]
    rw [mul_assoc (pinnedTheta _ _ (prodTwistD n₁ n₂ k (-k))), pinnedTheta_twisting_mul_prodTwistD,
      ← mul_assoc _ (pinnedTheta _ _ (prodTwistD _ _ _ _)), ← map_mul, prodTwistD_mul,
      mul_comm k a⁻¹, mul_comm (-k) b⁻¹, ← prodTwistD_mul, map_mul, mul_assoc]
  · simp only [Prod.snd_mul, Prod.snd_swap, prodTwistE]
    exact twisting_mul_pinnedTheta_prodTwistD n₁ n₂ a b

private lemma prodTwist_t0_mul_swap (n₁ n₂ : ℕ) (k : ℂˣ) (hk : k⁻¹ = k) :
    (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
        (prodTwistD n₁ n₂ k (-k) * endoscopicTwistingElement n₁ n₂),
      endoscopicTwistingElement n₁ n₂) *
      (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
        (prodTwistD n₁ n₂ k (-k) * endoscopicTwistingElement n₁ n₂),
        endoscopicTwistingElement n₁ n₂).swap =
      prodTwistE n₁ n₂ (k * (-1 : ℂˣ) ^ n₂) ((-k) * (-1 : ℂˣ) ^ n₁) := by
  have hθ_invol (y) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) (n₁ + n₂) y
  have hpar : endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂) =
      prodTwistD n₁ n₂ ((-1 : ℂˣ) ^ n₂) ((-1 : ℂˣ) ^ n₁) :=
    endoscopicTwistingElement_parity n₁ n₂
  have hθ_par : pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂) *
      endoscopicTwistingElement n₁ n₂ = pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
      (prodTwistD n₁ n₂ ((-1 : ℂˣ) ^ n₂) ((-1 : ℂˣ) ^ n₁)) := by
    simpa only [map_mul, hθ_invol] using congrArg (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)) hpar
  have hnegk : (-k)⁻¹ = -k := by rw [inv_neg, hk]
  ext1
  · simp only [Prod.fst_mul, Prod.fst_swap, prodTwistE, map_mul, mul_assoc, hθ_par]
    rw [← map_mul, prodTwistD_mul]
  · simp only [Prod.snd_mul, Prod.snd_swap, prodTwistE, map_mul]
    rw [← mul_assoc (endoscopicTwistingElement n₁ n₂), twisting_mul_pinnedTheta_prodTwistD,
      hk, hnegk, mul_assoc, hpar, prodTwistD_mul]

/-- Explicit product twisted endoscopic cocycle
$c_{\kappa, \mu_1, \mu_2} : W \to \mathrm{GL}_{n_1 + n_2}(\mathbb{C}) \times
\mathrm{GL}_{n_1 + n_2}(\mathbb{C})$ sending $v \in W_E$ to
$\mathrm{resProdUnitaryEmbed}(\mu_1(v) I_{n_1}, \mu_2(v) I_{n_2})$ and $v w_0$ to
$\bigl(\theta(\mathrm{diag}(\mu_1(v) I_{n_1}, \mu_2(v) I_{n_2})\,
\mathrm{diag}(\kappa(\pi(w_0)) I_{n_1}, -\kappa(\pi(w_0)) I_{n_2})\, u_0),\,
\mathrm{diag}(\mu_1(v) I_{n_1}, \mu_2(v) I_{n_2})\, u_0\bigr)$. -/
noncomputable def prodUnitaryToResCocycle (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (w : W) :
    GL (Fin (n₁ + n₂)) ℂ × GL (Fin (n₁ + n₂)) ℂ := by
  classical
  let κ₀ : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀))
  exact if hw : w ∈ (χ.comp π).ker then
    resProdUnitaryEmbed n₁ n₂ (μ₁ ⟨w, hw⟩ • 1, μ₂ ⟨w, hw⟩ • 1)
  else
    let v : (χ.comp π).ker := ⟨w * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    let Dᵥ := prodTwistD n₁ n₂ (μ₁ v) (μ₂ v); let Dκ := prodTwistD n₁ n₂ κ₀ (-κ₀)
    (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (Dᵥ * Dκ * endoscopicTwistingElement n₁ n₂),
     Dᵥ * endoscopicTwistingElement n₁ n₂)

/-- Evaluation of `prodUnitaryToResCocycle` on $W_E = \ker(\chi \circ \pi)$. -/
@[simp, grind =]
theorem prodUnitaryToResCocycle_mem (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (v : (χ.comp π).ker) :
    prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ (v : W) =
      resProdUnitaryEmbed n₁ n₂ (μ₁ v • 1, μ₂ v • 1) := by
  classical simp [prodUnitaryToResCocycle, v.2]

/-- Evaluation of `prodUnitaryToResCocycle` on the nontrivial coset $v w_0$. -/
@[simp, grind =]
theorem prodUnitaryToResCocycle_mul_w0 (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (v : (χ.comp π).ker) :
    prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ ((v : W) * w₀) =
      resProdUnitaryEmbed n₁ n₂ (μ₁ v • 1, μ₂ v • 1) *
        (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (blockDiagGL ℂ n₁ n₂
            (Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) • 1,
             (-Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀))) • 1) *
            endoscopicTwistingElement n₁ n₂), endoscopicTwistingElement n₁ n₂) := by
  classical
  have hv_mem : (v : W) * w₀ ∉ (χ.comp π).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_mul, show χ (π (v : W)) =
      1 from v.2, one_mul]
    exact hw₀
  simp only [prodUnitaryToResCocycle, hv_mem, ↓reduceDIte, mul_inv_cancel_right]
  ext1 <;> simp [prodTwistD, mul_assoc]

/-- **Exact crossed-cocycle characterization for product twisted endoscopy**:
`prodUnitaryToResCocycle` is a crossed $1$-cocycle for
`(weilResDualGaloisAction Γ χ (n₁ + n₂), π)` if and only if (whenever $1 \le n_i$)
$\mu_i(w_0 v w_0^{-1}) = \mu_i(v)^{-1}$ for all $v \in W_E$ alongside
$\mu_1(w_0^2) = \kappa(\pi(w_0)) (-1)^{n_2}$ and $\mu_2(w_0^2) = -\kappa(\pi(w_0)) (-1)^{n_1}$. -/
theorem isCrossedCocycle_prodUnitaryToResCocycle_iff (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ)
    {w₀ : W} (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) :
    SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction Γ χ (n₁ + n₂)) π
        (prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂) ↔
      (1 ≤ n₁ → (∀ v : (χ.comp π).ker,
          μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
        μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
          Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂) ∧
      (1 ≤ n₂ → (∀ v : (χ.comp π).ker,
          μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
        μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
          -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) := by
  let c := prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂; let φ :=
    weilResDualGaloisAction Γ χ (n₁ + n₂)
  let κ₀ : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀))
  let t₀ := (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
      (prodTwistD n₁ n₂ κ₀ (-κ₀) * endoscopicTwistingElement n₁ n₂),
        endoscopicTwistingElement n₁ n₂)
  have hc_mem : ∀ v : (χ.comp π).ker, c (v : W) = prodTwistE n₁ n₂ (μ₁ v) (μ₂ v) :=
    fun v ↦ prodUnitaryToResCocycle_mem π χ κ n₁ n₂ hw₀ μ₁ μ₂ v
  have hc_w0v : ∀ v : (χ.comp π).ker, c ((v : W) * w₀) = prodTwistE n₁ n₂ (μ₁ v) (μ₂ v) * t₀ :=
    fun v ↦ prodUnitaryToResCocycle_mul_w0 π χ κ n₁ n₂ hw₀ μ₁ μ₂ v
  have hc_w0 : c w₀ = t₀ := by
    have h := hc_w0v 1; rw [OneMemClass.coe_one, one_mul, map_one, map_one] at h
    have he1 : prodTwistE n₁ n₂ 1 1 = 1 := by
      dsimp only [prodTwistE, prodTwistD]; simp [show ((1 : GL (Fin n₁) ℂ), (1 : GL (Fin n₂) ℂ)) =
        1 from rfl]
    rwa [he1, one_mul] at h
  have hκ₀_inv : κ₀⁻¹ = κ₀ := units_map_intCast_inv (κ (π w₀))
  constructor
  · intro hc
    have hall : ∀ v : (χ.comp π).ker,
        prodTwistE n₁ n₂ (μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩)
          (μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩) =
        prodTwistE n₁ n₂ (μ₁ v)⁻¹ (μ₂ v)⁻¹ := fun v ↦ by
      let v' : (χ.comp π).ker := ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩
      have hstep : c (w₀ * (v : W)) = c w₀ * φ (π w₀) (c (v : W)) := hc.map_mul w₀ (v : W)
      rw [show w₀ * (v : W) = (v' : W) * w₀ from by simp [v', mul_assoc], hc_w0v v',
        show φ (π w₀) (c (v : W)) =
          (c (v : W)).swap from weilResDualGaloisAction_apply_of_ne_one (n₁ + n₂) hw₀ _,
        hc_w0, hc_mem v, prodTwist_t0_swap_mul] at hstep
      exact mul_right_cancel hstep
    have hsq : prodTwistE n₁ n₂ (μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) (μ₂ ⟨w₀ ^ 2,
      w0_sq_mem_ker π χ w₀⟩) =
        prodTwistE n₁ n₂ (κ₀ * (-1 : ℂˣ) ^ n₂) ((-κ₀) * (-1 : ℂˣ) ^ n₁) := by
      have hstep : c (w₀ * w₀) = c w₀ * φ (π w₀) (c w₀) := hc.map_mul w₀ w₀
      rw [show w₀ * w₀ =
        ((⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ : (χ.comp π).ker) : W) from by simp [sq], hc_mem _,
        show φ (π w₀) (c w₀) =
          (c w₀).swap from weilResDualGaloisAction_apply_of_ne_one (n₁ + n₂) hw₀ _,
        hc_w0, prodTwist_t0_mul_swap n₁ n₂ κ₀ hκ₀_inv] at hstep
      exact hstep
    have hsq' := (prodTwistE_inj_iff n₁ n₂ _ _ _ _).mp hsq
    exact ⟨fun hn₁ ↦ ⟨fun v ↦ ((prodTwistE_inj_iff n₁ n₂ _ _ _ _).mp (hall v)).1 hn₁, hsq'.1 hn₁⟩,
      fun hn₂ ↦ ⟨fun v ↦ ((prodTwistE_inj_iff n₁ n₂ _ _ _ _).mp (hall v)).2 hn₂, hsq'.2 hn₂⟩⟩
  · rintro ⟨h1, h2⟩; rw [SemidirectProduct.isCrossedCocycle_iff]; intro x y
    have hconjE : ∀ v : (χ.comp π).ker,
        prodTwistE n₁ n₂ (μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩)
          (μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩) =
            prodTwistE n₁ n₂ (μ₁ v)⁻¹ (μ₂ v)⁻¹ :=
      fun v ↦ (prodTwistE_inj_iff n₁ n₂ _ _ _ _).mpr ⟨fun hn₁ ↦ (h1 hn₁).1 v,
        fun hn₂ ↦ (h2 hn₂).1 v⟩
    have hsqE : prodTwistE n₁ n₂ (μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) (μ₂ ⟨w₀ ^ 2,
      w0_sq_mem_ker π χ w₀⟩) =
        prodTwistE n₁ n₂ (κ₀ * (-1 : ℂˣ) ^ n₂) ((-κ₀) * (-1 : ℂˣ) ^ n₁) :=
      (prodTwistE_inj_iff n₁ n₂ _ _ _ _).mpr ⟨fun hn₁ ↦ (h1 hn₁).2, fun hn₂ ↦ (h2 hn₂).2⟩
    by_cases hx : x ∈ (χ.comp π).ker <;> by_cases hy : y ∈ (χ.comp π).ker
    · let vx : (χ.comp π).ker := ⟨x, hx⟩; let vy : (χ.comp π).ker := ⟨y, hy⟩
      have hπx : χ (π x) = 1 := hx
      change c (x * y) = c x * φ (π x) (c y)
      rw [show x * y = ((vx * vy : (χ.comp π).ker) : W) from rfl, hc_mem,
        weilResDualGaloisAction_apply_of_eq_one (n₁ + n₂) hπx, show x = (vx : W) from rfl,
        show y = (vy : W) from rfl, hc_mem, hc_mem, map_mul, map_mul, prodTwistE_mul]
    · let vx : (χ.comp π).ker := ⟨x, hx⟩
      let vy : (χ.comp π).ker := ⟨y * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hy⟩
      have hπx : χ (π x) = 1 := hx
      change c (x * y) = c x * φ (π x) (c y)
      rw [show x * y = ((vx * vy : (χ.comp π).ker) : W) * w₀ from by simp [vx, vy, mul_assoc],
        hc_w0v, weilResDualGaloisAction_apply_of_eq_one (n₁ + n₂) hπx, show x = (vx : W) from rfl,
        show y = (vy : W) * w₀ from by simp [vy], hc_mem, hc_w0v, map_mul, map_mul,
          ← prodTwistE_mul, mul_assoc]
    · let vx : (χ.comp π).ker := ⟨x * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
      let vy : (χ.comp π).ker := ⟨y, hy⟩
      let vy' : (χ.comp π).ker := ⟨w₀ * (vy : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ vy⟩
      have hπx : χ (π x) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
      change c (x * y) = c x * φ (π x) (c y)
      rw [show x * y =
        ((vx * vy' : (χ.comp π).ker) : W) * w₀ from by simp [vx, vy, vy', mul_assoc], hc_w0v,
        weilResDualGaloisAction_apply_of_ne_one (n₁ + n₂) hπx, show x =
          (vx : W) * w₀ from by simp [vx],
        show y = (vy : W) from rfl, hc_w0v, hc_mem, mul_assoc (prodTwistE n₁ n₂ (μ₁ vx) (μ₂ vx)),
        prodTwist_t0_swap_mul, ← mul_assoc (prodTwistE n₁ n₂ (μ₁ vx) (μ₂ vx)), prodTwistE_mul,
        map_mul, map_mul, ← prodTwistE_mul, hconjE vy, prodTwistE_mul]
    · let vx : (χ.comp π).ker := ⟨x * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
      let vy : (χ.comp π).ker := ⟨y * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hy⟩
      let vy' : (χ.comp π).ker := ⟨w₀ * (vy : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ vy⟩
      let w0sq : (χ.comp π).ker := ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩
      have hπx : χ (π x) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
      change c (x * y) = c x * φ (π x) (c y)
      rw [show x * y =
        ((vx * vy' * w0sq : (χ.comp π).ker) : W) from by simp [vx, vy, vy', w0sq, sq, mul_assoc],
        hc_mem, map_mul, map_mul, map_mul, map_mul, ← prodTwistE_mul, ← prodTwistE_mul, hconjE vy,
          hsqE,
        weilResDualGaloisAction_apply_of_ne_one (n₁ + n₂) hπx, show x =
          (vx : W) * w₀ from by simp [vx],
        show y = (vy : W) * w₀ from by simp [vy], hc_w0v, hc_w0v, prod_swap_mul,
        mul_assoc (prodTwistE n₁ n₂ (μ₁ vx) (μ₂ vx)) t₀,
          ← mul_assoc t₀ (prodTwistE n₁ n₂ (μ₁ vy) (μ₂ vy)).swap,
        prodTwist_t0_swap_mul, mul_assoc (prodTwistE n₁ n₂ (μ₁ vy)⁻¹ (μ₂ vy)⁻¹),
        prodTwist_t0_mul_swap n₁ n₂ κ₀ hκ₀_inv, mul_assoc]

/-- Product twisted endoscopic $L$-homomorphism
$W \to {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_{n_1 + n_2})$ over $\pi$. -/
noncomputable def prodUnitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) :
    W →* ResLGroup Γ χ (n₁ + n₂) :=
  SemidirectProduct.lHomOfCocycle
    ((isCrossedCocycle_prodUnitaryToResCocycle_iff π χ κ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩)

/-- `prodUnitaryToResLHom` is an `L`-homomorphism over $\pi$. -/
theorem isLHom_prodUnitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) :
    SemidirectProduct.IsLHom π (prodUnitaryToResLHom π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2) :=
  SemidirectProduct.isLHom_lHomOfCocycle _

/-- Left component of `prodUnitaryToResLHom` equals `prodUnitaryToResCocycle`. -/
@[simp, grind =]
theorem left_prodUnitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) (w : W) :
    (prodUnitaryToResLHom π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w).left =
      prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ w := by
  unfold prodUnitaryToResLHom; exact SemidirectProduct.left_lHomOfCocycle _ w

/-- Right projection of `prodUnitaryToResLHom` equals `π w`. -/
@[simp, grind =]
theorem right_prodUnitaryToResLHom (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) (w : W) :
    (prodUnitaryToResLHom π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w).right = π w := by
  unfold prodUnitaryToResLHom; exact SemidirectProduct.right_lHomOfCocycle _ w

private lemma prodUnitaryToResCocycle_intertwine (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ)
    {w₀ : W} (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (w : W)
    (y : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    resProdUnitaryEmbed n₁ n₂ (prodUnitaryDualGaloisAction Γ χ n₁ n₂ (π w) y) *
        prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ w =
      prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ w *
        weilResDualGaloisAction Γ χ (n₁ + n₂) (π w) (resProdUnitaryEmbed n₁ n₂ y) := by
  let B := blockDiagGL ℂ n₁ n₂ y; let u₀ := endoscopicTwistingElement n₁ n₂
  by_cases hw : w ∈ (χ.comp π).ker
  · let v : (χ.comp π).ker := ⟨w, hw⟩; have hπ : χ (π w) = 1 := hw
    rw [prodUnitaryDualGaloisAction_apply, unitaryDualGaloisAction_apply_of_eq_one n₁ hπ,
      unitaryDualGaloisAction_apply_of_eq_one n₂ hπ,
      weilResDualGaloisAction_apply_of_eq_one (n₁ + n₂) hπ,
      show w = (v : W) from rfl, prodUnitaryToResCocycle_mem, ← map_mul, ← map_mul]
    exact congrArg (resProdUnitaryEmbed n₁ n₂)
      (Prod.ext (gl_smul_one_comm _ _).symm (gl_smul_one_comm _ _).symm)
  · let v : (χ.comp π).ker := ⟨w * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    let κ₀ : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀))
    have hπ : χ (π w) ≠ 1 := by simpa [MonoidHom.mem_ker] using hw
    have hθ_invol (z) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) (n₁ + n₂) z
    have hBθ_mul : blockDiagGL ℂ n₁ n₂
          (pinnedTheta (RingHom.id ℂ) n₁ y.1, pinnedTheta (RingHom.id ℂ) n₂ y.2) * u₀ =
        u₀ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) B := by
      have h := (endoscopicTwistingElement_intertwine_blockDiagGL n₁ n₂ y.1 y.2).symm
      rw [show (y.1, y.2) = y from rfl] at h
      calc _ = (u₀ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) B * u₀⁻¹) * u₀ := by rw [h]
        _ = _ := inv_mul_cancel_right _ _
    have hDcomm : ∀ a b : ℂˣ,
        blockDiagGL ℂ n₁ n₂
            (pinnedTheta (RingHom.id ℂ) n₁ y.1, pinnedTheta (RingHom.id ℂ) n₂ y.2) *
          blockDiagGL ℂ n₁ n₂ (a • 1, b • 1) =
        blockDiagGL ℂ n₁ n₂ (a • 1, b • 1) *
          blockDiagGL ℂ n₁ n₂
            (pinnedTheta (RingHom.id ℂ) n₁ y.1, pinnedTheta (RingHom.id ℂ) n₂ y.2) := fun a b ↦
      (blockDiagGL_central_comm ℂ n₁ n₂ a b
        (pinnedTheta (RingHom.id ℂ) n₁ y.1, pinnedTheta (RingHom.id ℂ) n₂ y.2)).symm
    rw [weilResDualGaloisAction_apply_of_ne_one (n₁ + n₂) hπ, prodUnitaryDualGaloisAction_apply,
      unitaryDualGaloisAction_apply_of_ne_one n₁ hπ, unitaryDualGaloisAction_apply_of_ne_one n₂ hπ,
      show w = (v : W) * w₀ from by simp [v], prodUnitaryToResCocycle_mul_w0]
    ext1
    · simp only [Prod.fst_mul, Prod.fst_swap, resProdUnitaryEmbed_apply, ← map_mul]
      rw [← mul_assoc _ (blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1)), hDcomm (μ₁ v) (μ₂ v),
        mul_assoc (blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1)), ← mul_assoc _ _ u₀,
        hDcomm κ₀ (-κ₀), mul_assoc (blockDiagGL ℂ n₁ n₂ (κ₀ • 1, (-κ₀) • 1)) _ u₀, hBθ_mul,
        ← mul_assoc _ u₀, ← mul_assoc _ _ (pinnedTheta _ _ B), map_mul, hθ_invol B]
    · simp only [Prod.snd_mul, Prod.snd_swap, resProdUnitaryEmbed_apply]
      rw [← mul_assoc _ (blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1)) u₀, hDcomm (μ₁ v) (μ₂ v),
        mul_assoc (blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1)), hBθ_mul, ← mul_assoc]

/-- Full product twisted endoscopic $L$-embedding
${}^L(U_{E/F}(n_1) \times U_{E/F}(n_2))_W \to {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_{n_1 + n_2})$
extending `resProdUnitaryEmbed n₁ n₂` and restricting to `prodUnitaryToResLHom` on $1 \rtimes W$. -/
noncomputable def prodUnitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) :
    (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[(prodUnitaryDualGaloisAction Γ χ n₁ n₂).comp π] W →*
      ResLGroup Γ χ (n₁ + n₂) where
  toFun x :=
    ⟨resProdUnitaryEmbed n₁ n₂ x.left * prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ x.right,
     π x.right⟩
  map_one' := by
    have hc := (isCrossedCocycle_prodUnitaryToResCocycle_iff π χ κ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩
    apply SemidirectProduct.ext <;> simp [hc.map_one]
  map_mul' x y := by
    have hc := (isCrossedCocycle_prodUnitaryToResCocycle_iff π χ κ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, MonoidHom.comp_apply,
        map_mul]
      rw [hc.map_mul x.right y.right, mul_assoc (resProdUnitaryEmbed n₁ n₂ x.left),
        ← mul_assoc _ (prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ x.right),
        prodUnitaryToResCocycle_intertwine]
      group
    · simp

/-- Left component of `prodUnitaryToResEmbedding`. -/
@[simp, grind =]
theorem left_prodUnitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁)
    (x : (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[(prodUnitaryDualGaloisAction Γ χ n₁ n₂).comp π] W) :
    (prodUnitaryToResEmbedding π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 x).left =
      resProdUnitaryEmbed n₁ n₂ x.left *
        prodUnitaryToResCocycle π χ κ n₁ n₂ hw₀ μ₁ μ₂ x.right := by
  unfold prodUnitaryToResEmbedding; rfl

/-- Restriction of `prodUnitaryToResEmbedding` to the dual identity component `inl`. -/
@[simp, grind =]
theorem prodUnitaryToResEmbedding_inl (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁)
    (g : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    prodUnitaryToResEmbedding π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 (SemidirectProduct.inl g) =
      SemidirectProduct.inl (resProdUnitaryEmbed n₁ n₂ g) := by
  unfold prodUnitaryToResEmbedding
  have hc := (isCrossedCocycle_prodUnitaryToResCocycle_iff π χ κ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩
  apply SemidirectProduct.ext <;> simp [hc.map_one]

/-- Restriction of `prodUnitaryToResEmbedding` to the Weil section `inr`. -/
@[simp, grind =]
theorem prodUnitaryToResEmbedding_inr (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) (w : W) :
    prodUnitaryToResEmbedding π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 (SemidirectProduct.inr w) =
      prodUnitaryToResLHom π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w := by
  unfold prodUnitaryToResLHom prodUnitaryToResEmbedding; apply SemidirectProduct.ext <;> simp

/-- `prodUnitaryToResEmbedding` is an `L`-homomorphism over
`π.comp SemidirectProduct.rightHom`. -/
theorem isLHom_prodUnitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W}
    (hw₀ : χ (π w₀) ≠ 1) (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁) :
    SemidirectProduct.IsLHom (π.comp SemidirectProduct.rightHom)
      (prodUnitaryToResEmbedding π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2) := by
  rw [SemidirectProduct.isLHom_iff]; intro x; rfl

private lemma prodTwist_ks_mem (n₁ n₂ : ℕ) (x : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) (a b : ℂˣ) :
    (1, endoscopicSignMatrix n₁ n₂) *
        weilResDualTheta (n₁ + n₂) (resProdUnitaryEmbed n₁ n₂ x * prodTwistE n₁ n₂ a b) *
        (1, endoscopicSignMatrix n₁ n₂)⁻¹ =
      resProdUnitaryEmbed n₁ n₂ x * prodTwistE n₁ n₂ a b := by
  let s₀ := endoscopicSignMatrix n₁ n₂; let D := blockDiagGL ℂ n₁ n₂ x * prodTwistD n₁ n₂ a b
  have hθ_invol (y) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) (n₁ + n₂) y
  have hcomm : D * s₀ = s₀ * D := by
    rw [commute_endoscopicSignMatrix_iff_mem_range]; exact ⟨x * (a • 1, b • 1),
      by rw [map_mul]; rfl⟩
  have heq : resProdUnitaryEmbed n₁ n₂ x * prodTwistE n₁ n₂ a b =
      (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) D, D) :=
    Prod.ext (by simp only [Prod.fst_mul, resProdUnitaryEmbed_apply, prodTwistE, ← map_mul, D]) rfl
  rw [heq]
  exact Prod.ext (by simp [hθ_invol]) (by
    change s₀ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) D) *
      s₀⁻¹ = D; rw [hθ_invol, ← hcomm]; group)

private lemma prodTwist_ks_w0 (n₁ n₂ : ℕ) (x : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ)
    (k : ℂˣ) (hk : k⁻¹ = k) (a b : ℂˣ) :
    (1, endoscopicSignMatrix n₁ n₂) *
        weilResDualTheta (n₁ + n₂)
          (resProdUnitaryEmbed n₁ n₂ x * (resProdUnitaryEmbed n₁ n₂ (a • 1, b • 1) *
            (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
                (blockDiagGL ℂ n₁ n₂ (k • 1, (-k) • 1) * endoscopicTwistingElement n₁ n₂),
              endoscopicTwistingElement n₁ n₂))) *
        ((1, endoscopicSignMatrix n₁ n₂)⁻¹ :
          GL (Fin (n₁ + n₂)) ℂ × GL (Fin (n₁ + n₂)) ℂ).swap =
      k • (resProdUnitaryEmbed n₁ n₂ x * (resProdUnitaryEmbed n₁ n₂ (a • 1, b • 1) *
        (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
            (blockDiagGL ℂ n₁ n₂ (k • 1, (-k) • 1) * endoscopicTwistingElement n₁ n₂),
          endoscopicTwistingElement n₁ n₂))) := by
  let s₀ := endoscopicSignMatrix n₁ n₂; let u₀ := endoscopicTwistingElement n₁ n₂
  let D := blockDiagGL ℂ n₁ n₂ x * prodTwistD n₁ n₂ a b
  let Dκ := prodTwistD n₁ n₂ k (-k); let Dk := prodTwistD n₁ n₂ k k
  have hθ_invol (y) := pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) (n₁ + n₂) y
  have hcomm : D * s₀ = s₀ * D := by
    rw [commute_endoscopicSignMatrix_iff_mem_range]; exact ⟨x * (a • 1, b • 1),
      by rw [map_mul]; rfl⟩
  have hs_inv : s₀⁻¹ = s₀ := endoscopicSignMatrix_inv n₁ n₂
  have hs_prodD : s₀ = prodTwistD n₁ n₂ 1 (-1) := by
    dsimp only [s₀, prodTwistD]; rw [one_smul, endoscopicSignMatrix_eq_blockDiagGL]
  have hDk_smul : Dk = k • (1 : GL (Fin (n₁ + n₂)) ℂ) := by
    dsimp only [Dk, prodTwistD]
    exact (blockDiagGL_smul ℂ n₁ n₂ k (1, 1)).trans
      (by rw [show ((1 : GL (Fin n₁) ℂ), (1 : GL (Fin n₂) ℂ)) = 1 from rfl, map_one])
  have hkk : k * k = 1 := by simpa [hk] using mul_inv_cancel k
  have hDk_Dκ : Dk * Dκ = s₀ := by
    dsimp only [Dk, Dκ]; rw [prodTwistD_mul, hkk, mul_neg, hkk, hs_prodD]
  have hs_Dκ : s₀ * Dκ = Dk := by
    dsimp only [Dk, Dκ]; rw [hs_prodD, prodTwistD_mul, one_mul, neg_mul_neg, one_mul]
  have hDk_comm : Dk * D = D * Dk := by rw [hDk_smul, gl_smul_mul, gl_mul_smul, one_mul, mul_one]
  have hθu₀_s : pinnedTheta (RingHom.id ℂ) (n₁ + n₂) u₀ * s₀ =
      pinnedTheta (RingHom.id ℂ) (n₁ + n₂) s₀ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) u₀ := by
    have h := congrArg (pinnedTheta (RingHom.id ℂ) (n₁ + n₂))
      (endoscopicTwistingElement_intertwine_sign n₁ n₂)
    rw [map_mul, map_mul, map_inv, hθ_invol] at h; dsimp only [u₀, s₀]; rw [← h]; group
  have hk_θ : ∀ y : GL (Fin (n₁ + n₂)) ℂ,
      k • pinnedTheta (RingHom.id ℂ) (n₁ + n₂) y =
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (k • y) := fun y ↦ by
    rw [← one_mul (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) y), ← gl_smul_mul, ← hk,
      ← pinnedTheta_scalar_one, ← map_mul, hk, gl_smul_mul, one_mul]
  have hleft_eq :
      resProdUnitaryEmbed n₁ n₂ x * (resProdUnitaryEmbed n₁ n₂ (a • 1, b • 1) *
          (pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
              (blockDiagGL ℂ n₁ n₂ (k • 1, (-k) • 1) * endoscopicTwistingElement n₁ n₂),
            endoscopicTwistingElement n₁ n₂)) =
        (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (D * (Dκ * u₀)), D * u₀) := by
    dsimp only [D, prodTwistD, Dκ, u₀]
    refine Prod.ext ?_ (by simp only [Prod.snd_mul, resProdUnitaryEmbed_apply, mul_assoc])
    simp only [Prod.fst_mul, resProdUnitaryEmbed_apply]; rw [← map_mul, ← map_mul, ← mul_assoc]
  rw [hleft_eq, prod_smul_eq_mk]
  change (1, s₀) * _ * ((1, s₀)⁻¹ : GL (Fin (n₁ + n₂)) ℂ × GL (Fin (n₁ + n₂)) ℂ).swap = _
  ext1
  · simp only [weilResDualTheta_apply, Prod.fst_mul, Prod.fst_swap, Prod.snd_inv, one_mul, hs_inv]
    rw [hk_θ, ← one_mul (D * (Dκ * u₀)), ← gl_smul_mul, ← hDk_smul, ← mul_assoc Dk D (Dκ * u₀),
      hDk_comm, mul_assoc D Dk (Dκ * u₀), ← mul_assoc Dk Dκ u₀, hDk_Dκ, map_mul _ D (s₀ * u₀),
      map_mul _ s₀ u₀, map_mul _ D u₀, mul_assoc, hθu₀_s]
  · simp only [weilResDualTheta_apply, Prod.snd_mul, Prod.snd_swap, Prod.fst_inv, inv_one, mul_one]
    rw [hθ_invol, ← mul_assoc s₀ D (Dκ * u₀), ← hcomm, mul_assoc D s₀ (Dκ * u₀),
      ← mul_assoc s₀ Dκ u₀, hs_Dκ, hDk_smul, gl_smul_mul, one_mul, gl_mul_smul]

/-- **Exact Kottwitz–Shelstad twisted endoscopic identity for $(n_1, n_2)$**:
whenever $\kappa : \Gamma \to \mathbb{Z}^\times$ is trivial on $\ker(\chi)$ (in particular for
$\kappa = 1$ and $\kappa = \chi$), the embedding $\xi = \mathrm{prodUnitaryToResEmbedding}$
satisfies $s \widehat{\theta}(\xi(x)_{\mathrm{left}}) \varphi_R(\pi(x_{\mathrm{right}}))(s^{-1}) =
\kappa(\pi(x_{\mathrm{right}})) \cdot \xi(x)_{\mathrm{left}}$ for $s = (1, s_{n_1, n_2})$. -/
theorem twistedEndoscopic_prodUnitaryToResEmbedding (π : W →* Γ) (χ κ : Γ →* ℤˣ)
    (hκ : ∀ γ : Γ, χ γ = 1 → κ γ = 1) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ =
        -Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π w₀)) * (-1 : ℂˣ) ^ n₁)
    (x : (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[(prodUnitaryDualGaloisAction Γ χ n₁ n₂).comp π] W) :
    (prodResTwistedDatum n₁ n₂ rfl).s *
        weilResDualTheta (n₁ + n₂)
          (prodUnitaryToResEmbedding π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 x).left *
        weilResDualGaloisAction Γ χ (n₁ + n₂) (π x.right)
          (prodResTwistedDatum n₁ n₂ rfl).s⁻¹ =
      Units.map (Int.castRingHom ℂ).toMonoidHom (κ (π x.right)) •
        (prodUnitaryToResEmbedding π χ κ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 x).left := by
  have hs_eq : (prodResTwistedDatum n₁ n₂ rfl).s = (1, endoscopicSignMatrix n₁ n₂) := by
    rw [prodResTwistedDatum_s]; simp
  rw [left_prodUnitaryToResEmbedding, hs_eq]
  by_cases hw : x.right ∈ (χ.comp π).ker
  · let v : (χ.comp π).ker := ⟨x.right, hw⟩; have hπx : χ (π x.right) = 1 := hw
    rw [weilResDualGaloisAction_apply_of_eq_one (n₁ + n₂) hπx, hκ (π x.right) hπx, map_one,
      one_smul, show x.right = (v : W) from rfl, prodUnitaryToResCocycle_mem]
    exact prodTwist_ks_mem n₁ n₂ x.left (μ₁ v) (μ₂ v)
  · let v : (χ.comp π).ker := ⟨x.right * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    have hπx : χ (π x.right) ≠ 1 := by simpa [MonoidHom.mem_ker] using hw
    have hκx : κ (π x.right) = κ (π w₀) := by
      rw [show x.right = (v : W) * w₀ from by simp [v], map_mul, map_mul, hκ _ v.2, one_mul]
    rw [weilResDualGaloisAction_apply_of_ne_one (n₁ + n₂) hπx, hκx,
      show x.right = (v : W) * w₀ from by simp [v], prodUnitaryToResCocycle_mul_w0]
    exact prodTwist_ks_w0 n₁ n₂ x.left _ (units_map_intCast_inv (κ (π w₀))) (μ₁ v) (μ₂ v)

end ProdLEmbedding

/-! ### 5. Concrete Witness over $\Gamma = \mathbb{Z}/2\mathbb{Z}$ and $W =
  \mathbb{Z}/4\mathbb{Z}$ -/

section Witness

private def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℤˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
    simpa [toAdd_mul] using h (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private def zmodFourToZModTwo : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (if (Multiplicative.toAdd x).val % 2 = 0 then 0 else 1)
  map_one' := by decide
  map_mul' x y := by
    have h : ∀ a b : ZMod 4, (if (a + b).val % 2 = 0 then (0 : ZMod 2) else 1) =
        (if a.val % 2 = 0 then 0 else 1) + (if b.val % 2 = 0 then 0 else 1) := by decide
    simpa [toAdd_mul, ← ofAdd_add] using h (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private lemma mem_ker_zmodFour_iff (a : ZMod 4) :
    Multiplicative.ofAdd a ∈ (zmodTwoSignChar.comp zmodFourToZModTwo).ker ↔ a = 0 ∨ a = 2 := by
  have h : ∀ x : ZMod 4, (if (if x.val % 2 = 0 then (0 : ZMod 2) else 1) = 0 then
      (1 : ℤˣ) else -1) = 1 ↔ x = 0 ∨ x = 2 := by decide
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  dsimp only [zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_ofAdd, toAdd_ofAdd]; exact h a

private def zmodFourSign : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℤˣ where
  toFun v := if Multiplicative.toAdd v.1 = 0 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have h : ∀ a b : ZMod 4, a = 0 ∨ a = 2 → b = 0 ∨ b = 2 → (if a + b = 0 then (1 : ℤˣ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
    have ha := (mem_ker_zmodFour_iff (Multiplicative.toAdd u.1)).mp
      (by simpa only [ofAdd_toAdd] using u.2)
    have hb := (mem_ker_zmodFour_iff (Multiplicative.toAdd v.1)).mp
      (by simpa only [ofAdd_toAdd] using v.2)
    simpa [toAdd_mul] using h (Multiplicative.toAdd u.1) (Multiplicative.toAdd v.1) ha hb

private noncomputable def zmodFourEndoscopicChar :
    (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp zmodFourSign

/-- **Concrete $\kappa \in \{1, \omega_{E/F}\}$ witness over $\Gamma = \mathbb{Z}/2\mathbb{Z}$
and $W = \mathbb{Z}/4\mathbb{Z}$**: verifies exact crossed-cocycle selection for both
$\kappa = 1$ and $\kappa = \chi$ in the simple ($n = 1$, $\varepsilon = 1$) and product
($n_1 = n_2 = 1$) cases. -/
theorem weilRestrictionEndoscopy_kappa_witness :
    ∃ (χ : Multiplicative (ZMod 2) →* ℤˣ)
      (π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2))
      (w₀ : Multiplicative (ZMod 4)) (hw₀ : χ (π w₀) ≠ 1)
      (μ : (χ.comp π).ker →* ℂˣ),
      w₀ ^ 2 ≠ 1 ∧ χ (π w₀) = -1 ∧
      SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 1) π
        (unitaryToResCocycle π χ 1 1 hw₀ 1 1) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 1) π
        (unitaryToResCocycle π χ 1 1 hw₀ 1 μ) ∧
      SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 1) π
        (unitaryToResCocycle π χ χ 1 hw₀ 1 μ) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 1) π
        (unitaryToResCocycle π χ χ 1 hw₀ 1 1) ∧
      SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (prodUnitaryToResCocycle π χ 1 1 1 hw₀ μ 1) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (prodUnitaryToResCocycle π χ 1 1 1 hw₀ 1 μ) ∧
      SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (prodUnitaryToResCocycle π χ χ 1 1 hw₀ 1 μ) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (prodUnitaryToResCocycle π χ χ 1 1 hw₀ μ 1) := by
  let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  have hpi : zmodTwoSignChar (zmodFourToZModTwo w₀) = -1 := by
    dsimp only [w₀, zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]; decide
  have hw₀ : zmodTwoSignChar (zmodFourToZModTwo w₀) ≠ 1 := by rw [hpi]; decide
  have hw2 : w₀ ^ 2 ≠ 1 := fun hsq ↦ by
    have h' := congrArg Multiplicative.toAdd hsq; revert h'; decide
  have hcomm : ∀ v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker,
      (⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
        w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ :
        (zmodTwoSignChar.comp zmodFourToZModTwo).ker) = v := fun v ↦
    Subtype.ext (by dsimp only; rw [mul_comm w₀ (v : Multiplicative (ZMod 4)),
      mul_assoc, mul_inv_cancel, mul_one])
  have hμ_inv : ∀ v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker,
      zmodFourEndoscopicChar ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
        w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
      (zmodFourEndoscopicChar v)⁻¹ := fun v ↦ by
    rw [hcomm v]; exact (units_map_intCast_inv _).symm
  have hμ_sq : zmodFourEndoscopicChar
      ⟨w₀ ^ 2, w0_sq_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀⟩ = (-1 : ℂˣ) := by
    have hs : zmodFourSign ⟨w₀ ^ 2, w0_sq_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀⟩ = -1 := by
      dsimp only [zmodFourSign, w₀, MonoidHom.coe_mk, OneHom.coe_mk]; rw [toAdd_pow, toAdd_ofAdd]
      decide
    rw [zmodFourEndoscopicChar, MonoidHom.comp_apply, hs, units_map_intCast_neg_one]
  have h1_inv : ∀ v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker,
      (1 : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ)
        ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
          w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
      ((1 : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ) v)⁻¹ := by simp
  refine ⟨zmodTwoSignChar, zmodFourToZModTwo, w₀, hw₀, zmodFourEndoscopicChar, hw2, hpi,
    (isCrossedCocycle_unitaryToResCocycle_iff _ _ _ _ hw₀ _ _).mpr fun _ ↦ ⟨h1_inv, by simp⟩,
    fun h ↦ ?_, (isCrossedCocycle_unitaryToResCocycle_iff _ _ _ _ hw₀ _ _).mpr
      fun _ ↦ ⟨hμ_inv, by rw [hμ_sq, one_mul, hpi, units_map_intCast_neg_one]⟩,
    fun h ↦ ?_, (isCrossedCocycle_prodUnitaryToResCocycle_iff _ _ _ 1 1 hw₀ _ _).mpr
      ⟨fun _ ↦ ⟨hμ_inv, by simp [hμ_sq]⟩, fun _ ↦ ⟨h1_inv, by simp⟩⟩,
    fun h ↦ ?_, (isCrossedCocycle_prodUnitaryToResCocycle_iff _ _ _ 1 1 hw₀ _ _).mpr
      ⟨fun _ ↦ ⟨h1_inv, by simp [hpi]⟩, fun _ ↦ ⟨hμ_inv, by simp [hμ_sq, hpi]⟩⟩, fun h ↦ ?_⟩
  · have hb := congrArg Units.val
      (((isCrossedCocycle_unitaryToResCocycle_iff _ _ _ _ hw₀ _ _).mp h) (le_refl 1)).2
    rw [hμ_sq, MonoidHom.one_apply, mul_one, map_one] at hb; norm_num at hb
  · have hb := congrArg Units.val
      (((isCrossedCocycle_unitaryToResCocycle_iff _ _ _ _ hw₀ _ _).mp h) (le_refl 1)).2
    rw [MonoidHom.one_apply, one_mul, hpi, units_map_intCast_neg_one] at hb; norm_num at hb
  · have hb := congrArg Units.val
      (((isCrossedCocycle_prodUnitaryToResCocycle_iff _ _ _ 1 1 hw₀ _ _).mp h).1 (le_refl 1)).2
    simp only [MonoidHom.one_apply, pow_one, map_one, one_mul] at hb; norm_num at hb
  · have hb := congrArg Units.val
      (((isCrossedCocycle_prodUnitaryToResCocycle_iff _ _ _ 1 1 hw₀ _ _).mp h).1 (le_refl 1)).2
    simp only [hμ_sq, hpi, units_map_intCast_neg_one, pow_one, mul_neg, mul_one, neg_neg] at hb
    norm_num at hb

end Witness

end UnitaryEndoscopy
