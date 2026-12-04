module

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import Mathlib.Topology.Algebra.MulAction

import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
import PaperLib.Dynamics.Minimal.Factor

/-!
# Ellis–Gottschalk Enveloping Group, Auslander Coalescence, and Topological Halmos–von Neumann

This module builds on `PaperLib.Dynamics.Minimal.EllisSemigroup.Basic` and
`PaperLib.Dynamics.Minimal.Equicontinuous.Basic` to establish the enveloping topological group,
coalescence, and topological Halmos–von Neumann theorems:
1. When a monoid or group acts uniformly equicontinuously on a compact Hausdorff uniform space $X$,
   the Ellis enveloping semigroup `MulAction.EllisSemigroup G X` is a compact Hausdorff topological
   group (`instGroup`, `instIsTopologicalGroup`) acting jointly continuously by homeomorphisms
   (`toHomeomorph`).
2. **Auslander's Coalescence Theorem**: every minimal uniformly equicontinuous group action on a
   compact Hausdorff uniform space is coalescent
   (`MulAction.instIsCoalescentOfIsMinimalOfIsUniformEquicontinuous`,
   `AddAction.instIsCoalescentOfIsMinimalOfIsUniformEquicontinuous`), and every continuous
   equivariant self-map is automatically bijective and a homeomorphism.
3. **Topological Halmos–von Neumann Theorem**: when $G$ is commutative, `EllisSemigroup G X` is a
   compact Hausdorff abelian topological group (`instCommGroup`), evaluation at any basepoint $x_0$
   yields an equivariant homeomorphism `EllisSemigroup.evalHomeomorph`, and continuous equivariant
   self-maps are uniquely determined by their value at $x_0$
   (`MulAction.eq_of_equivariant_apply_eq`, `AddAction.eq_of_equivariant_apply_eq`).

## Main declarations

- `MulAction.EllisSemigroup.uniformEquicontinuous`, `MulAction.EllisSemigroup.instContinuousSMul`,
  `MulAction.EllisSemigroup.instContinuousMul`, `MulAction.EllisSemigroup.instGroup`,
  `MulAction.EllisSemigroup.instIsTopologicalGroup`, `MulAction.EllisSemigroup.toHomeomorph`:
  the Ellis–Gottschalk enveloping topological group.
- `MulAction.bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous`,
  `MulAction.isHomeomorph_of_equivariant_of_isMinimal_isUniformEquicontinuous`,
  `MulAction.homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous`,
  `MulAction.instIsCoalescentOfIsMinimalOfIsUniformEquicontinuous`,
  `AddAction.instIsCoalescentOfIsMinimalOfIsUniformEquicontinuous`: Auslander's automatic
  invertibility and coalescence theorem.
- `MulAction.EllisSemigroup.instCommGroup`,
  `MulAction.EllisSemigroup.denseRange_toEllisSemigroupMonoidHom`,
  `MulAction.EllisSemigroup.evalHomeomorph`,
  `MulAction.EllisSemigroup.existsUnique_eq_of_equivariant`,
  `MulAction.eq_of_equivariant_apply_eq`, `AddAction.eq_of_equivariant_apply_eq`: the topological
  Halmos–von Neumann theorem and simple transitivity of continuous equivariant self-maps.
-/

@[expose] public section

open Filter Function Set UniformSpace
open scoped Uniformity Topology Pointwise

namespace MulAction

namespace EllisSemigroup

section UniformEquicontinuousAction

variable {M X : Type*} [UniformSpace X] [SMul M X] [IsUniformEquicontinuous M X]

/-- When $M$ acts uniformly equicontinuously on $X$, the family of all enveloping maps
$p \in E(M, X)$ is uniformly equicontinuous on $X$. -/
theorem uniformEquicontinuous :
    UniformEquicontinuous (fun p : EllisSemigroup M X ↦ (p : X → X)) := by
  intro V hV
  rcases mem_uniformity_isClosed hV with ⟨W, hW, hWcl, hWV⟩
  filter_upwards [IsUniformEquicontinuous.uniformEquicontinuous (M := M) (X := X) W hW]
  rintro ⟨x, y⟩ hxy p
  have hcl : IsClosed {q : EllisSemigroup M X | (q x, q y) ∈ W} :=
    hWcl.preimage ((continuous_eval x).prodMk (continuous_eval y))
  exact hWV (closure_minimal (by rintro _ ⟨m, rfl⟩; exact hxy m) hcl
    (denseRange_toEllisSemigroup p))

/-- The evaluation action of `EllisSemigroup M X` on $X$ is uniformly equicontinuous whenever $M$
acts uniformly equicontinuously on $X$. -/
instance instIsUniformEquicontinuous : IsUniformEquicontinuous (EllisSemigroup M X) X :=
  ⟨uniformEquicontinuous⟩

/-- Every element $p \in E(M, X)$ of a uniformly equicontinuous action is uniformly continuous on
$X$. -/
theorem uniformContinuous (p : EllisSemigroup M X) : UniformContinuous (p : X → X) :=
  uniformEquicontinuous.uniformContinuous p

/-- Joint continuity (`ContinuousSMul (EllisSemigroup M X) X`) of the evaluation action
$(p, x) \mapsto p(x)$ when $M$ acts uniformly equicontinuously on $X$. -/
instance instContinuousSMul : ContinuousSMul (EllisSemigroup M X) X where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨p₀, x₀⟩
    rw [ContinuousAt, (nhds_basis_uniformity (𝓤 X).basis_sets).tendsto_right_iff]
    intro V hV
    rcases comp_symm_mem_uniformity_sets hV with ⟨W, hW, _, hWV⟩
    obtain ⟨U, hU, hUW⟩ := isUniformEquicontinuous_iff_entourage.mp
      (instIsUniformEquicontinuous (M := M) (X := X)) W hW
    have hp_nhds : {p : EllisSemigroup M X | (p x₀, p₀ x₀) ∈ W} ∈ 𝓝 p₀ :=
      (continuous_eval x₀).continuousAt (mem_nhds_right (p₀ x₀) hW)
    filter_upwards [prod_mem_nhds hp_nhds (mem_nhds_right x₀ hU)]
    exact fun ⟨p, x⟩ ⟨hp, hx⟩ ↦ hWV ⟨p x₀, hUW hx p, hp⟩

end UniformEquicontinuousAction

section ContinuousComposition

variable {M X : Type*} [Monoid M] [UniformSpace X] [MulAction M X] [IsUniformEquicontinuous M X]

/-- Joint continuity of composition $(p, q) \mapsto p \cdot q$ on `EllisSemigroup M X` when $M$
acts uniformly equicontinuously on $X$. -/
instance instContinuousMul : ContinuousMul (EllisSemigroup M X) where
  continuous_mul := by
    refine isInducing_coe.continuous_iff.mpr (continuous_pi fun x ↦ ?_)
    change Continuous (fun pq : EllisSemigroup M X × EllisSemigroup M X ↦ pq.1 • (pq.2 x))
    exact continuous_smul.comp (continuous_fst.prodMk ((continuous_eval x).comp continuous_snd))

end ContinuousComposition

section EnvelopingGroup

variable {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [IsUniformEquicontinuous G X]

/-- **Ellis–Gottschalk Enveloping Group Invertibility**: when a group $G$ acts uniformly
equicontinuously on a compact Hausdorff uniform space $X$, every $p \in E(G, X)$ admits a
two-sided inverse $q \in E(G, X)$ satisfying $q \cdot p = 1$ and $p \cdot q = 1$. -/
theorem exists_left_right_inv (p : EllisSemigroup G X) :
    ∃ q : EllisSemigroup G X, q * p = 1 ∧ p * q = 1 := by
  have huniv : Semigroup.IsMinimalLeftIdeal (EllisSemigroup G X) Set.univ :=
    isMinimalLeftIdeal_iff_eq_univ_of_isDistal.mpr rfl
  have hprin : ∀ z : EllisSemigroup G X, (· * z) '' Set.univ = Set.univ := fun z ↦
    principal_eq_of_isMinimalLeftIdeal huniv (Set.mem_univ z)
  obtain ⟨q, -, hqp⟩ : 1 ∈ (· * p) '' Set.univ := (hprin p).symm ▸ Set.mem_univ 1
  obtain ⟨r, -, hrq⟩ : 1 ∈ (· * q) '' Set.univ := (hprin q).symm ▸ Set.mem_univ 1
  dsimp only at hqp hrq
  have hrp : r = p := by
    calc r = r * (q * p) := by rw [hqp, mul_one]
      _ = (r * q) * p := (mul_assoc r q p).symm
      _ = p := by rw [hrq, one_mul]
  exact ⟨q, hqp, hrp ▸ hrq⟩

/-- Inversion operation on `EllisSemigroup G X` for a uniformly equicontinuous group action on a
compact Hausdorff uniform space. -/
noncomputable instance instInv : Inv (EllisSemigroup G X) where
  inv p := Classical.choose (exists_left_right_inv p)

/-- Left-inverse law $p^{-1} \cdot p = 1$ in `EllisSemigroup G X`. -/
theorem inv_mul_cancel_self (p : EllisSemigroup G X) : p⁻¹ * p = 1 :=
  (Classical.choose_spec (exists_left_right_inv p)).1

/-- Right-inverse law $p \cdot p^{-1} = 1$ in `EllisSemigroup G X`. -/
theorem mul_inv_cancel_self (p : EllisSemigroup G X) : p * p⁻¹ = 1 :=
  (Classical.choose_spec (exists_left_right_inv p)).2

/-- **Ellis–Gottschalk Enveloping Group**: `EllisSemigroup G X` is a group under map composition
whenever $G$ acts uniformly equicontinuously on a compact Hausdorff uniform space $X$. -/
noncomputable instance instGroup : Group (EllisSemigroup G X) :=
  { instMonoid with inv := Inv.inv, inv_mul_cancel := inv_mul_cancel_self }

/-- Continuity of inversion $p \mapsto p^{-1}$ on `EllisSemigroup G X` via compactness of its
closed graph in $E(G, X) \times E(G, X)$. -/
instance instContinuousInv : ContinuousInv (EllisSemigroup G X) where
  continuous_inv := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hgraph : IsClosed {qp : EllisSemigroup G X × EllisSemigroup G X | qp.2 * qp.1 = 1} :=
      isClosed_eq (continuous_mul.comp continuous_swap) continuous_const
    have hcpt : IsCompact
        ({qp : EllisSemigroup G X × EllisSemigroup G X | qp.2 * qp.1 = 1} ∩ (Set.univ ×ˢ F)) :=
      (hgraph.inter (isClosed_univ.prod hF)).isCompact
    have himg : Prod.fst ''
        ({qp : EllisSemigroup G X × EllisSemigroup G X | qp.2 * qp.1 = 1} ∩ (Set.univ ×ˢ F)) =
        (Inv.inv : EllisSemigroup G X → EllisSemigroup G X) ⁻¹' F := by
      ext p
      refine ⟨?_, fun hp ↦ ⟨(p, p⁻¹), ⟨inv_mul_cancel p, trivial, hp⟩, rfl⟩⟩
      rintro ⟨⟨p', q⟩, ⟨hqp, -, hqF⟩, rfl⟩
      have hqp' : q * p' = 1 := hqp
      have hq : q = p'⁻¹ := by
        calc q = q * (p' * p'⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = (q * p') * p'⁻¹ := (mul_assoc q p' p'⁻¹).symm
          _ = p'⁻¹ := by rw [hqp', one_mul]
      change p'⁻¹ ∈ F
      rwa [← hq]
    exact himg ▸ (hcpt.image continuous_fst).isClosed

/-- **Ellis–Gottschalk Enveloping Topological Group**: `EllisSemigroup G X` is a compact Hausdorff
topological group whenever $G$ acts uniformly equicontinuously on a compact Hausdorff uniform
space $X$. -/
instance instIsTopologicalGroup : IsTopologicalGroup (EllisSemigroup G X) := {}

/-- Every element $p \in E(G, X)$ of a uniformly equicontinuous group action on a compact Hausdorff
uniform space $X$ is a homeomorphism of $X$ with inverse $p^{-1} \in E(G, X)$. -/
noncomputable def toHomeomorph (p : EllisSemigroup G X) : X ≃ₜ X where
  toFun := p
  invFun := (p⁻¹ : EllisSemigroup G X)
  left_inv x := by change (p⁻¹ * p) x = x; rw [inv_mul_cancel, one_apply]
  right_inv x := by change (p * p⁻¹) x = x; rw [mul_inv_cancel, one_apply]
  continuous_toFun := (uniformContinuous p).continuous
  continuous_invFun := (uniformContinuous p⁻¹).continuous

/-- Pointwise evaluation of `MulAction.EllisSemigroup.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_apply (p : EllisSemigroup G X) (x : X) : p.toHomeomorph x = p x := rfl

/-- Pointwise evaluation of the inverse of `MulAction.EllisSemigroup.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_symm_apply (p : EllisSemigroup G X) (x : X) :
    p.toHomeomorph.symm x = (p⁻¹ : EllisSemigroup G X) x := rfl

end EnvelopingGroup

end EllisSemigroup

section AuslanderCoalescence

variable {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [MulAction.IsMinimal G X] [IsUniformEquicontinuous G X]

/-- **Auslander's Automatic Invertibility Theorem**: if a group $G$ acts minimally and uniformly
equicontinuously on a compact Hausdorff uniform space $X$, then every continuous $G$-equivariant
self-map $f : X \to X$ is bijective (without assuming surjectivity of $f$ in advance). -/
theorem bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g • x) = g • f x) : Bijective f := by
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    obtain ⟨x₀⟩ := hne
    refine ⟨?_, surjective_of_isMinimal hfc hfeq⟩
    have hcomm : ∀ (p : EllisSemigroup G X) (x : X), f (p x) = p (f x) := fun p x ↦
      closure_minimal (by rintro _ ⟨g, rfl⟩; exact hfeq g x)
        (isClosed_eq (hfc.comp (EllisSemigroup.continuous_eval x))
          (EllisSemigroup.continuous_eval (f x)))
        (EllisSemigroup.denseRange_toEllisSemigroup p)
    have hrange_eval : Set.range (fun p : EllisSemigroup G X ↦ p x₀) = Set.univ := by
      rw [← EllisSemigroup.closure_orbit_eq_range, (MulAction.dense_orbit G x₀).closure_eq]
    obtain ⟨k₀, hk₀⟩ : f x₀ ∈ Set.range (fun p : EllisSemigroup G X ↦ p x₀) :=
      hrange_eval.symm ▸ Set.mem_univ (f x₀)
    dsimp only at hk₀
    let H : Set (EllisSemigroup G X) := {h | h x₀ = x₀}
    have hHcl : IsClosed H := isClosed_eq (EllisSemigroup.continuous_eval x₀) continuous_const
    let a : EllisSemigroup G X := k₀⁻¹
    have haH : ∀ h ∈ H, a * h * a⁻¹ ∈ H := by
      intro h hh
      change (k₀⁻¹ * h * k₀⁻¹⁻¹) x₀ = x₀
      rw [inv_inv, EllisSemigroup.mul_apply, EllisSemigroup.mul_apply, hk₀, ← hcomm h x₀, hh, ← hk₀]
      change (k₀⁻¹ * k₀) x₀ = x₀
      rw [inv_mul_cancel, EllisSemigroup.one_apply]
    have ha_pow_H : ∀ (m : ℕ), ∀ h ∈ H, a ^ m * h * (a ^ m)⁻¹ ∈ H := by
      intro m
      induction m with
      | zero => intro h hh; simpa only [pow_zero, one_mul, inv_one, mul_one] using hh
      | succ m ih =>
        intro h hh
        have heq : a * (a ^ m * h * (a ^ m)⁻¹) * a⁻¹ = a ^ (m + 1) * h * (a ^ (m + 1))⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
        exact heq ▸ haH _ (ih h hh)
    let S : Set (EllisSemigroup G X) := closure (Set.range fun n : ℕ ↦ a ^ (n + 1))
    have hSne : S.Nonempty := ⟨a ^ 1, subset_closure ⟨0, rfl⟩⟩
    have hSmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
      have hleft : ∀ n : ℕ, ∀ v ∈ S, a ^ (n + 1) * v ∈ S := by
        intro n v hv
        have hcont : Continuous (fun z : EllisSemigroup G X ↦ a ^ (n + 1) * z) :=
          continuous_const.mul continuous_id
        have hrng : Set.range (fun m : ℕ ↦ a ^ (m + 1)) ⊆
            (fun z : EllisSemigroup G X ↦ a ^ (n + 1) * z) ⁻¹' S := by
          rintro _ ⟨m, rfl⟩
          exact subset_closure ⟨n + 1 + m, by
            dsimp only; rw [show n + 1 + m + 1 = (n + 1) + (m + 1) by omega, pow_add]⟩
        exact closure_minimal hrng (isClosed_closure.preimage hcont) hv
      intro u hu v hv
      have hcont : Continuous (fun z : EllisSemigroup G X ↦ z * v) :=
        continuous_id.mul continuous_const
      exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact hleft n v hv)
        (isClosed_closure.preimage hcont) hu
    obtain ⟨e, heS, he_idem⟩ := EllisSemigroup.exists_isIdempotentElem_of_isCompact_subsemigroup
      hSne isClosed_closure.isCompact hSmul
    have h1S : (1 : EllisSemigroup G X) ∈ S :=
      (mul_left_cancel (he_idem.eq.trans (mul_one e).symm)) ▸ heS
    have hainv_mem : a⁻¹ ∈ closure (Set.range fun m : ℕ ↦ a ^ m) := by
      have hcont : Continuous (fun z : EllisSemigroup G X ↦ a⁻¹ * z) :=
        continuous_const.mul continuous_id
      have himg := image_closure_subset_closure_image hcont ⟨1, h1S, mul_one a⁻¹⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by dsimp only; rw [pow_succ', inv_mul_cancel_left]⟩
    have hk₀H : ∀ h' ∈ H, k₀ * h' * k₀⁻¹ ∈ H := by
      intro h' hh'
      have hmem : a⁻¹ * h' * a⁻¹⁻¹ ∈ H := closure_minimal
        (by rintro _ ⟨m, rfl⟩; exact ha_pow_H m h' hh')
        (hHcl.preimage ((continuous_id.mul continuous_const).mul continuous_inv)) hainv_mem
      simpa only [a, inv_inv] using hmem
    intro x₁ x₂ hx12
    obtain ⟨p₁, hp₁⟩ : x₁ ∈ Set.range (fun p : EllisSemigroup G X ↦ p x₀) :=
      hrange_eval.symm ▸ Set.mem_univ x₁
    obtain ⟨p₂, hp₂⟩ : x₂ ∈ Set.range (fun p : EllisSemigroup G X ↦ p x₀) :=
      hrange_eval.symm ▸ Set.mem_univ x₂
    dsimp only at hp₁ hp₂
    have hh' : k₀⁻¹ * p₂⁻¹ * p₁ * k₀ ∈ H := by
      change (k₀⁻¹ * p₂⁻¹ * p₁ * k₀) x₀ = x₀
      have hval : (p₁ * k₀) x₀ = (p₂ * k₀) x₀ := by
        rw [EllisSemigroup.mul_apply, EllisSemigroup.mul_apply, hk₀, ← hcomm p₁ x₀, ← hcomm p₂ x₀,
          hp₁, hp₂, hx12]
      simpa only [EllisSemigroup.mul_apply, mul_assoc] using
        (congrArg (fun z ↦ (k₀⁻¹ * p₂⁻¹) z) hval).trans (by
          change (k₀⁻¹ * (p₂⁻¹ * (p₂ * k₀))) x₀ = x₀
          rw [← mul_assoc p₂⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel, EllisSemigroup.one_apply])
    have hp21 : p₂⁻¹ * p₁ ∈ H := by
      have heq : k₀ * (k₀⁻¹ * p₂⁻¹ * p₁ * k₀) * k₀⁻¹ = p₂⁻¹ * p₁ := by
        calc k₀ * (k₀⁻¹ * p₂⁻¹ * p₁ * k₀) * k₀⁻¹
            = (k₀ * k₀⁻¹) * (p₂⁻¹ * p₁) * (k₀ * k₀⁻¹) := by simp only [mul_assoc]
          _ = 1 * (p₂⁻¹ * p₁) * 1 := by rw [mul_inv_cancel]
          _ = p₂⁻¹ * p₁ := by rw [one_mul, mul_one]
      exact heq ▸ hk₀H _ hh'
    have hp1_eq : p₁ x₀ = p₂ x₀ := by
      calc p₁ x₀ = (p₂ * p₂⁻¹) (p₁ x₀) := by rw [mul_inv_cancel, EllisSemigroup.one_apply]
        _ = p₂ ((p₂⁻¹ * p₁) x₀) := rfl
        _ = p₂ x₀ := congrArg (fun z ↦ p₂ z) hp21
    rw [← hp₁, ← hp₂, hp1_eq]
  · rw [not_nonempty_iff] at hne
    exact ⟨fun x ↦ hne.elim x, fun y ↦ hne.elim y⟩

/-- Every continuous $G$-equivariant self-map of a minimal uniformly equicontinuous compact
Hausdorff $G$-space is a homeomorphism (`IsHomeomorph f`). -/
theorem isHomeomorph_of_equivariant_of_isMinimal_isUniformEquicontinuous {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g • x) = g • f x) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr
    ⟨hfc, bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous hfc hfeq⟩

/-- Bundled homeomorphism promoted from any continuous $G$-equivariant self-map of a minimal
uniformly equicontinuous compact Hausdorff $G$-space. -/
noncomputable def homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g • x) = g • f x) : X ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f
      (bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous hfc hfeq)) hfc

/-- Pointwise evaluation of
`MulAction.homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous`. -/
@[simp, grind =]
theorem homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous_apply {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g • x) = g • f x) (x : X) :
    homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous (G := G) hfc hfeq x = f x := rfl

/-- **Auslander's Coalescence Theorem**: every minimal uniformly equicontinuous group action on a
compact Hausdorff uniform space is coalescent. -/
instance instIsCoalescentOfIsMinimalOfIsUniformEquicontinuous : IsCoalescent G X where
  bijective_of_surjective _ hfc _ hfeq :=
    bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous hfc hfeq

end AuslanderCoalescence

section HalmosVonNeumann

/-- When a commutative monoid $M$ acts uniformly equicontinuously on a Hausdorff uniform space $X$,
multiplication in `EllisSemigroup M X` is commutative. -/
theorem EllisSemigroup.mul_comm {M X : Type*} [CommMonoid M] [UniformSpace X] [T2Space X]
    [MulAction M X] [IsUniformEquicontinuous M X] (p q : EllisSemigroup M X) : p * q = q * p := by
  have hleft : ∀ m : M, ∀ r : EllisSemigroup M X,
      EllisSemigroup.toEllisSemigroup m * r = r * EllisSemigroup.toEllisSemigroup m := by
    intro m r
    have hcl : IsClosed {s : EllisSemigroup M X |
        EllisSemigroup.toEllisSemigroup m * s = s * EllisSemigroup.toEllisSemigroup m} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    exact closure_minimal (by
      rintro _ ⟨n, rfl⟩
      change EllisSemigroup.toEllisSemigroup (X := X) m * EllisSemigroup.toEllisSemigroup n =
        EllisSemigroup.toEllisSemigroup n * EllisSemigroup.toEllisSemigroup m
      rw [← EllisSemigroup.toEllisSemigroup_mul, ← EllisSemigroup.toEllisSemigroup_mul,
        _root_.mul_comm]) hcl (EllisSemigroup.denseRange_toEllisSemigroup r)
  exact closure_minimal (by rintro _ ⟨m, rfl⟩; exact hleft m q)
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    (EllisSemigroup.denseRange_toEllisSemigroup p)

/-- The canonical monoid homomorphism `toEllisSemigroupMonoidHom : M →* EllisSemigroup M X` has
dense range in `EllisSemigroup M X`. -/
theorem EllisSemigroup.denseRange_toEllisSemigroupMonoidHom {M X : Type*} [Monoid M]
    [TopologicalSpace X] [MulAction M X] [ContinuousConstSMul M X] :
    DenseRange (EllisSemigroup.toEllisSemigroupMonoidHom : M →* EllisSemigroup M X) :=
  EllisSemigroup.denseRange_toEllisSemigroup

variable {G X : Type*} [CommGroup G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [IsUniformEquicontinuous G X]

/-- **Topological Halmos–von Neumann Commutative Enveloping Group**: when a commutative group $G$
acts uniformly equicontinuously on a compact Hausdorff uniform space $X$, `EllisSemigroup G X` is a
compact Hausdorff commutative topological group. -/
noncomputable instance EllisSemigroup.instCommGroup : CommGroup (EllisSemigroup G X) :=
  { EllisSemigroup.instGroup with mul_comm := EllisSemigroup.mul_comm }

section MinimalHalmosVonNeumann

variable [MulAction.IsMinimal G X]

/-- Under a minimal uniformly equicontinuous action of a commutative group $G$ on a compact
Hausdorff uniform space $X$, evaluation $p \mapsto p(x_0)$ at any basepoint $x_0 \in X$ is
bijective from `EllisSemigroup G X` onto $X$. -/
theorem EllisSemigroup.bijective_eval (x₀ : X) :
    Bijective (fun p : EllisSemigroup G X ↦ p x₀) := by
  have hrange : Set.range (fun p : EllisSemigroup G X ↦ p x₀) = Set.univ := by
    rw [← EllisSemigroup.closure_orbit_eq_range, (MulAction.dense_orbit G x₀).closure_eq]
  refine ⟨fun p q hpq ↦ ?_, Set.range_eq_univ.mp hrange⟩
  dsimp only at hpq
  let r : EllisSemigroup G X := q⁻¹ * p
  have hrx₀ : r x₀ = x₀ := by
    change (q⁻¹ * p) x₀ = x₀
    rw [EllisSemigroup.mul_apply, hpq, ← EllisSemigroup.mul_apply, inv_mul_cancel,
      EllisSemigroup.one_apply]
  have hr1 : r = 1 := by
    ext x
    obtain ⟨s, rfl⟩ : x ∈ Set.range (fun s : EllisSemigroup G X ↦ s x₀) :=
      hrange.symm ▸ Set.mem_univ x
    dsimp only
    calc r (s x₀) = (r * s) x₀ := rfl
      _ = (s * r) x₀ := by rw [EllisSemigroup.mul_comm]
      _ = s x₀ := by change s (r x₀) = s x₀; rw [hrx₀]
      _ = (1 : EllisSemigroup G X) (s x₀) := rfl
  calc p = (q * q⁻¹) * p := by rw [mul_inv_cancel, one_mul]
    _ = q * r := mul_assoc q q⁻¹ p
    _ = q := by rw [hr1, mul_one]

variable (G) in
/-- **Topological Halmos–von Neumann Evaluation Homeomorphism**: for a commutative group $G$ acting
minimally and uniformly equicontinuously on a compact Hausdorff uniform space $X$ with basepoint
$x_0 \in X$, evaluation $\mathrm{ev}_{x_0} : E(G, X) \simeq_{\mathrm{top}} X$ identifies $X$
equivariantly with the compact Hausdorff abelian group $E(G, X)$. -/
noncomputable def EllisSemigroup.evalHomeomorph (x₀ : X) : EllisSemigroup G X ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p : EllisSemigroup G X ↦ p x₀) (EllisSemigroup.bijective_eval x₀))
    (EllisSemigroup.continuous_eval x₀)

/-- Pointwise evaluation of `MulAction.EllisSemigroup.evalHomeomorph`. -/
@[simp, grind =]
theorem EllisSemigroup.evalHomeomorph_apply (x₀ : X) (p : EllisSemigroup G X) :
    EllisSemigroup.evalHomeomorph G x₀ p = p x₀ := rfl

/-- Equivariance of `EllisSemigroup.evalHomeomorph`: evaluation intertwines left translation by
$\iota(g) = \tau_g$ on $E(G, X)$ with the action of $g \in G$ on $X$. -/
theorem EllisSemigroup.evalHomeomorph_toEllisSemigroup_mul (x₀ : X) (g : G)
    (p : EllisSemigroup G X) :
    EllisSemigroup.evalHomeomorph G x₀ (EllisSemigroup.toEllisSemigroup g * p) =
      g • EllisSemigroup.evalHomeomorph G x₀ p := rfl

/-- **Simple Transitivity of Enveloping Translations**: on a nonempty minimal uniformly
equicontinuous compact Hausdorff $G$-space with $G$ commutative, every continuous $G$-equivariant
map $f : X \to X$ is given by a unique $p \in E(G, X)$. -/
theorem EllisSemigroup.existsUnique_eq_of_equivariant [Nonempty X] {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g • x) = g • f x) :
    ∃! p : EllisSemigroup G X, ∀ x : X, f x = p x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp, hp_uniq⟩ := (EllisSemigroup.bijective_eval (G := G) x₀).existsUnique (f x₀)
  refine ⟨p, ?_, fun q hq ↦ hp_uniq q (hq x₀).symm⟩
  have hcomm : ∀ (s : EllisSemigroup G X) (x : X), f (s x) = s (f x) := fun s x ↦
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact hfeq g x)
      (isClosed_eq (hfc.comp (EllisSemigroup.continuous_eval x))
        (EllisSemigroup.continuous_eval (f x)))
      (EllisSemigroup.denseRange_toEllisSemigroup s)
  intro x
  obtain ⟨s, rfl⟩ := (EllisSemigroup.bijective_eval (G := G) x₀).surjective x
  dsimp only at hp ⊢
  calc f (s x₀) = s (p x₀) := by rw [hcomm s x₀, hp]
    _ = (s * p) x₀ := rfl
    _ = (p * s) x₀ := by rw [EllisSemigroup.mul_comm]
    _ = p (s x₀) := rfl

/-- **Endomorphism Rigidity (Halmos–von Neumann)**: for a commutative group $G$ acting minimally
and uniformly equicontinuously on a compact Hausdorff uniform space $X$, any two continuous
$G$-equivariant maps $f_1, f_2 : X \to X$ agreeing at a single point $x_0 \in X$ are equal
everywhere. -/
theorem eq_of_equivariant_apply_eq {f₁ f₂ : X → X}
    (hf₁c : Continuous f₁) (hf₁eq : ∀ g : G, ∀ x : X, f₁ (g • x) = g • f₁ x)
    (hf₂c : Continuous f₂) (hf₂eq : ∀ g : G, ∀ x : X, f₂ (g • x) = g • f₂ x)
    {x₀ : X} (hx₀ : f₁ x₀ = f₂ x₀) : f₁ = f₂ := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨p₁, hp₁, -⟩ := EllisSemigroup.existsUnique_eq_of_equivariant (G := G) hf₁c hf₁eq
  obtain ⟨p₂, hp₂, -⟩ := EllisSemigroup.existsUnique_eq_of_equivariant (G := G) hf₂c hf₂eq
  have hp_eq : p₁ = p₂ := (EllisSemigroup.bijective_eval (G := G) x₀).injective
    ((hp₁ x₀).symm.trans (hx₀.trans (hp₂ x₀)))
  ext x; rw [hp₁ x, hp₂ x, hp_eq]

end MinimalHalmosVonNeumann

end HalmosVonNeumann

end MulAction

namespace AddAction

section AuslanderCoalescenceAdd

variable {G X : Type*} [AddGroup G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [AddAction G X] [AddAction.IsMinimal G X] [AddAction.IsUniformEquicontinuous G X]

/-- **Auslander's Automatic Invertibility Theorem** (additive form): if an additive group $G$ acts
minimally and uniformly equicontinuously on a compact Hausdorff uniform space $X$, then every
continuous $G$-equivariant self-map $f : X \to X$ is bijective. -/
theorem bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) : Bijective f := by
  have : MulAction.IsMinimal (Multiplicative G) X :=
    MulAction.isMinimal_multiplicative_iff.mpr inferInstance
  exact MulAction.bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous
    (G := Multiplicative G) hfc fun g x ↦ hfeq (Multiplicative.toAdd g) x

/-- Every continuous $G$-equivariant self-map of a minimal uniformly equicontinuous compact
Hausdorff additive $G$-space is a homeomorphism (`IsHomeomorph f`). -/
theorem isHomeomorph_of_equivariant_of_isMinimal_isUniformEquicontinuous {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr
    ⟨hfc, bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous hfc hfeq⟩

/-- Bundled homeomorphism promoted from any continuous $G$-equivariant self-map of a minimal
uniformly equicontinuous compact Hausdorff additive $G$-space. -/
noncomputable def homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) : X ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f
      (bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous hfc hfeq)) hfc

/-- Pointwise evaluation of
`AddAction.homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous`. -/
@[simp, grind =]
theorem homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous_apply {f : X → X}
    (hfc : Continuous f) (hfeq : ∀ g : G, ∀ x : X, f (g +ᵥ x) = g +ᵥ f x) (x : X) :
    homeomorphOfEquivariantOfIsMinimalIsUniformEquicontinuous (G := G) hfc hfeq x = f x := rfl

/-- **Auslander's Coalescence Theorem** (additive form): every minimal uniformly equicontinuous
additive group action on a compact Hausdorff uniform space is coalescent. -/
instance instIsCoalescentOfIsMinimalOfIsUniformEquicontinuous : AddAction.IsCoalescent G X where
  bijective_of_surjective _ hfc _ hfeq :=
    bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous hfc hfeq

end AuslanderCoalescenceAdd

/-- **Endomorphism Rigidity (Halmos–von Neumann, additive form)**: for a commutative additive group
$G$ acting minimally and uniformly equicontinuously on a compact Hausdorff uniform space $X$, any
two continuous $G$-equivariant maps $f_1, f_2 : X \to X$ agreeing at a single point $x_0 \in X$ are
equal everywhere. -/
theorem eq_of_equivariant_apply_eq {G X : Type*} [AddCommGroup G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [AddAction G X] [AddAction.IsMinimal G X]
    [AddAction.IsUniformEquicontinuous G X] {f₁ f₂ : X → X}
    (hf₁c : Continuous f₁) (hf₁eq : ∀ g : G, ∀ x : X, f₁ (g +ᵥ x) = g +ᵥ f₁ x)
    (hf₂c : Continuous f₂) (hf₂eq : ∀ g : G, ∀ x : X, f₂ (g +ᵥ x) = g +ᵥ f₂ x)
    {x₀ : X} (hx₀ : f₁ x₀ = f₂ x₀) : f₁ = f₂ := by
  have : MulAction.IsMinimal (Multiplicative G) X :=
    MulAction.isMinimal_multiplicative_iff.mpr inferInstance
  exact MulAction.eq_of_equivariant_apply_eq (G := Multiplicative G) hf₁c
    (fun g x ↦ hf₁eq (Multiplicative.toAdd g) x) hf₂c
    (fun g x ↦ hf₂eq (Multiplicative.toAdd g) x) hx₀

end AddAction

end
