/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.ComplexReflectionGroup.OrbitAbelianization

/-!
# Exceptional Primitive Reflection Groups $G_{26}$ and $G_{28} = W(F_4)$ and Their Abelianizations

Concrete unitary root-reflection realizations of the rank-$3$ Hessian group
$G_{26} \le \mathrm{GL}_3(\mathbb{C})$ and the rank-$4$ Weyl group
$G_{28} = W(F_4) \le \mathrm{GL}_4(\mathbb{C})$, their cubic and quartic covariant intertwining
actions, nontrivial reflection-free commutator subgroups, and independent orbit abelianizations
$G_{26}^{\mathrm{ab}} \simeq C_2 \times C_3$ (cyclic of order $6$) and
$G_{28}^{\mathrm{ab}} \simeq C_2 \times C_2$ (non-cyclic of order $4$).

Every theorem in this module is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ComplexReflectionGroup.groupG26`, `PaperLib.ComplexReflectionGroup.g26CubicMap`,
  `PaperLib.ComplexReflectionGroup.g26CubicAction`,
  `PaperLib.ComplexReflectionGroup.g26CubicFixSubgroup`,
  `PaperLib.ComplexReflectionGroup.g26ScalarChar`,
  `PaperLib.ComplexReflectionGroup.g26OrbitHom`: Hessian group $G_{26}$, Hesse cubic covariant,
  and orbit-separating homomorphisms.
* `PaperLib.ComplexReflectionGroup.groupG28`, `PaperLib.ComplexReflectionGroup.g28QuarticMap`,
  `PaperLib.ComplexReflectionGroup.g28QuarticAction`,
  `PaperLib.ComplexReflectionGroup.g28QuarticFixSubgroup`,
  `PaperLib.ComplexReflectionGroup.g28QuarticDetHom`,
  `PaperLib.ComplexReflectionGroup.g28ScalarChar`,
  `PaperLib.ComplexReflectionGroup.g28OrbitHom`: $F_4$ Weyl group $G_{28}$, quartic covariant,
  $2 \times 2$ determinant character, and orbit-separating homomorphisms.

## Main results

* `PaperLib.ComplexReflectionGroup.isReflectionGroup_groupG26`,
  `PaperLib.ComplexReflectionGroup.isUnitary_of_mem_groupG26`,
  `PaperLib.ComplexReflectionGroup.fixedSubmodule_groupG26_eq_bot`,
  `PaperLib.ComplexReflectionGroup.reflectionRank_groupG26`,
  `PaperLib.ComplexReflectionGroup.hasIndependentOrbitAbelianization_groupG26`,
  `PaperLib.ComplexReflectionGroup.g26AbelianizationMulEquiv`,
  `PaperLib.ComplexReflectionGroup.natCard_abelianization_groupG26`,
  `PaperLib.ComplexReflectionGroup.isCyclic_abelianization_groupG26`: $G_{26}$ is a full-rank
  unitary reflection group with cyclic abelianization of order $6$.
* `PaperLib.ComplexReflectionGroup.isReflectionGroup_groupG28`,
  `PaperLib.ComplexReflectionGroup.isUnitary_of_mem_groupG28`,
  `PaperLib.ComplexReflectionGroup.fixedSubmodule_groupG28_eq_bot`,
  `PaperLib.ComplexReflectionGroup.reflectionRank_groupG28`,
  `PaperLib.ComplexReflectionGroup.hasIndependentOrbitAbelianization_groupG28`,
  `PaperLib.ComplexReflectionGroup.g28AbelianizationMulEquiv`,
  `PaperLib.ComplexReflectionGroup.natCard_abelianization_groupG28`,
  `PaperLib.ComplexReflectionGroup.not_isCyclic_abelianization_groupG28`: $G_{28}$ is a full-rank
  unitary reflection group with non-cyclic abelianization of order $4$.

## References

* G. C. Shephard and J. A. Todd, *Finite unitary reflection groups*, Canad. J. Math. **6**
  (1954), 274–304. doi:10.4153/cjm-1954-028-3
* M. Broué, G. Malle, and R. Rouquier, *Complex reflection groups, braid groups, Hecke algebras*,
  J. Reine Angew. Math. **500** (1998), 127–190. doi:10.1515/crll.1998.064
* G. I. Lehrer and D. E. Taylor, *Unitary Reflection Groups*, Austral. Math. Soc. Lect. Ser. **20**,
  Cambridge Univ. Press, 2009. ISBN 9780521749893
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer-Verlag, Berlin, 2002.
  ISBN 3540426507
-/

public section

namespace PaperLib.ComplexReflectionGroup

open _root_.ComplexReflectionGroup
open scoped commutatorElement

section ExceptionalHelpers

private lemma neg1_ne1 : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
  have hv : (-1 : ℂ) = 1 := congr_arg Units.val h; norm_num at hv

private lemma neg1_sq : (-1 : ℂˣ) ^ 2 = 1 := by ext; norm_num

private lemma ord_refl_neg1 {d : ℕ} {a : Fin d → ℂ} (ha : a ≠ 0) :
    orderOf (rootReflection a (-1 : ℂˣ)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_rootReflection ha, orderOf_eq_prime neg1_sq neg1_ne1]

private lemma ord_refl_w3 {d : ℕ} {a : Fin d → ℂ} (ha : a ≠ 0) :
    orderOf (rootReflection a (primRootUnits 3)) = 3 := by
  rw [orderOf_rootReflection ha,
    ← (isPrimitiveRoot_primRootUnits (by decide : (3 : ℕ) ≠ 0)).eq_orderOf]

private lemma primRootUnits_three_cubed : (primRootUnits 3) ^ 3 = 1 :=
  (isPrimitiveRoot_primRootUnits (by decide : (3 : ℕ) ≠ 0)).pow_eq_one

private lemma primRootComplex_three_cubed : (primRootComplex 3) ^ 3 = 1 :=
  (isPrimitiveRoot_primRootComplex (by decide : (3 : ℕ) ≠ 0)).pow_eq_one

private lemma primRootComplex_three_add_sq : (primRootComplex 3) ^ 2 + primRootComplex 3 + 1 = 0 :=
  (mul_eq_zero.mp (by linear_combination primRootComplex_three_cubed :
    (primRootComplex 3 - 1) * ((primRootComplex 3) ^ 2 + primRootComplex 3 + 1) = 0)).resolve_left
    (sub_ne_zero.mpr ((isPrimitiveRoot_primRootComplex (by decide : (3 : ℕ) ≠ 0)).ne_one
      (by decide)))

private lemma eq_of_pow_three_eq_one {ζ : ℂˣ} (hζ : ζ ^ 3 = 1) :
    ζ = 1 ∨ ζ = primRootUnits 3 ∨ ζ = (primRootUnits 3) ^ 2 := by
  have hval : (ζ : ℂ) ^ 3 - 1 = 0 :=
    sub_eq_zero.mpr (by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one])
  have hfac : ((ζ : ℂ) - 1) * ((ζ : ℂ) - primRootComplex 3) *
      ((ζ : ℂ) - (primRootComplex 3) ^ 2) = 0 := by
    linear_combination hval + (-(ζ : ℂ) ^ 2 + primRootComplex 3 * (ζ : ℂ) - primRootComplex 3 + 1) *
      primRootComplex_three_add_sq
  rcases mul_eq_zero.mp hfac with h12 | h3
  · exact (mul_eq_zero.mp h12).imp (fun h ↦ Units.ext (sub_eq_zero.mp h))
      fun h ↦ Or.inl (Units.ext (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (Units.ext (by
      rw [Units.val_pow_eq_pow_val, val_primRootUnits]; exact sub_eq_zero.mp h3)))

private lemma rootReflection_mem_of_sq_eq_one {d : ℕ} {H : Subgroup ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))}
    {a : Fin d → ℂ} (hr : rootReflection a (-1 : ℂˣ) ∈ H) {ζ : ℂˣ} (hζ : ζ ^ 2 = 1) :
    rootReflection a ζ ∈ H := by
  rcases (sq_eq_one_iff.mp (Units.val_pow_eq_pow_val ζ 2 ▸ congrArg Units.val hζ)).imp
      (Units.ext (v := 1)) (Units.ext (v := -1)) with rfl | rfl <;> [simp; exact hr]

private lemma rootReflection_mem_of_cubed_eq_one {d : ℕ}
    {H : Subgroup ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))} {a : Fin d → ℂ}
    (hr : rootReflection a (primRootUnits 3) ∈ H) {ζ : ℂˣ} (hζ : ζ ^ 3 = 1) :
    rootReflection a ζ ∈ H := by
  rcases eq_of_pow_three_eq_one hζ with rfl | rfl | rfl
  · simp
  · exact hr
  · rw [← rootReflection_pow]; exact H.pow_mem hr 2

private lemma rootReflectionSubgroup_eq_zpowers_neg_one {d : ℕ}
    {G : Subgroup ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))} {a : Fin d → ℂ}
    (hr : rootReflection a (-1 : ℂˣ) ∈ G)
    (hsq : ∀ ξ : unitary ℂ, rootReflection a (Unitary.toUnits ξ) ∈ G →
      (Unitary.toUnits ξ) ^ 2 = 1) :
    rootReflectionSubgroup G a = Subgroup.zpowers (rootReflection a (-1 : ℂˣ)) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rintro _ ⟨hgG, ξ, rfl⟩
    exact rootReflection_mem_of_sq_eq_one (Subgroup.mem_zpowers _) (hsq ξ hgG)
  · rw [mem_rootReflectionSubgroup_iff]; exact ⟨hr, -1, congr_arg _ (Units.ext rfl)⟩

private lemma covariant_intertwine_of_mem_closure {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Φ : V → Fin 2 → ℂ} {A : (V ≃ₗ[ℂ] V) → (Fin 2 → ℂ) → Fin 2 → ℂ} {S : Set (V ≃ₗ[ℂ] V)}
    (u w : V) (c : ℂ) (hu : Φ u = ![1, 0]) (hw : Φ w = ![-c, 1])
    (hA : ∀ g x, A g x = (x 0 + c * x 1) • Φ (g u) + x 1 • Φ (g w))
    (hord : ∀ s ∈ S, orderOf s = 2 ∨ orderOf s = 3) (hS : ∀ s ∈ S, ∀ v, Φ (s v) = A s (Φ v))
    {g : V ≃ₗ[ℂ] V} (hg : g ∈ Subgroup.closure S) (v : V) : Φ (g v) = A g (Φ v) := by
  have h1 : ∀ z, Φ ((1 : V ≃ₗ[ℂ] V) z) = A 1 (Φ z) := fun z ↦ by
    ext i; rw [hA, FunLike.coe_one_eq_id, id_eq, id_eq, id_eq, hu, hw]
    fin_cases i <;> (dsimp; ring)
  have hmul : ∀ {x y : V ≃ₗ[ℂ] V}, (∀ z, Φ (x z) = A x (Φ z)) → (∀ z, Φ (y z) = A y (Φ z)) →
      ∀ z, Φ ((x * y) z) = A (x * y) (Φ z) := fun {x y} hx hy z ↦ by
    rw [mul_apply_eq_comp, hx (y z), hy z, hA (x * y), mul_apply_eq_comp x y u,
      mul_apply_eq_comp x y w, hx (y u), hx (y w)]
    ext i; simp only [hA, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  suffices h : (∀ z, Φ (g z) = A g (Φ z)) ∧ (∀ z, Φ (g⁻¹ z) = A g⁻¹ (Φ z)) from h.1 v
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    refine ⟨hS s hs, ?_⟩; have hs1 := pow_orderOf_eq_one s
    rcases hord s hs with h2 | h3
    · exact (inv_eq_iff_mul_eq_one.mpr (by simpa [h2, sq] using hs1)) ▸ hS s hs
    · exact (inv_eq_iff_mul_eq_one.mpr (by simpa [h3, pow_succ, sq, mul_assoc] using hs1)) ▸
        hmul (hS s hs) (hS s hs)
  | one => exact ⟨h1, by rw [inv_one]; exact h1⟩
  | mul x y _ _ ihx ihy => exact ⟨hmul ihx.1 ihy.1, mul_inv_rev x y ▸ hmul ihy.2 ihx.2⟩
  | inv x _ ihx => exact ⟨ihx.2, inv_inv x ▸ ihx.1⟩

private lemma pow_map_eq_one_of_forall_mem_closure {Γ M : Type*} [Group Γ] [CommGroup M]
    {G : Subgroup Γ} {S : Set Γ} (hG : G = Subgroup.closure S) (f : G →* M) (n : ℕ)
    (hS : ∀ s (hs : s ∈ S), f ⟨s, hG ▸ Subgroup.subset_closure hs⟩ ^ n = 1) (g : G) :
    f g ^ n = 1 := by
  subst hG; rcases g with ⟨g, hg⟩; induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => rw [show (⟨1, Subgroup.one_mem _⟩ : Subgroup.closure S) = 1 from rfl, map_one, one_pow]
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Subgroup.closure S) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl,
      map_mul, mul_pow, ihx, ihy, mul_one]
  | inv x hx ihx =>
    rw [show (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Subgroup.closure S) = ⟨x, hx⟩⁻¹ from rfl,
      map_inv, inv_pow, ihx, inv_one]

private lemma commutator_apply_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a b : V ≃ₗ[ℂ] V) (v : V) : ⁅a, b⁆ (b (a v)) = a (b v) :=
  congr_fun (congr_arg DFunLike.coe (by group : ⁅a, b⁆ * (b * a) = a * b)) v

private lemma commutatorSubgroup_ne_bot_of_notMem {V W : Type*} [AddCommGroup V] [Module ℂ V]
    {G : Subgroup (V ≃ₗ[ℂ] V)} {Φ : V → W} {a b : V ≃ₗ[ℂ] V} (ha : a ∈ G) (hb : b ∈ G)
    (hnot : ⁅a, b⁆ ∉ covariantFixSubgroup Φ) : G.commutatorSubgroup ≠ ⊥ := fun hbot ↦ by
  have hmem : ⁅a, b⁆ ∈ G.commutatorSubgroup :=
    G.commutatorSubgroup_eq_commutator ▸ Subgroup.commutator_mem_commutator ha hb
  rw [hbot, Subgroup.mem_bot] at hmem; exact hnot (hmem ▸ (covariantFixSubgroup Φ).one_mem)

private lemma commutatorSubgroup_ne_self_of_isUnitary {d : ℕ}
    {G : Subgroup ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))} (hU : ∀ g ∈ G, g.IsUnitary)
    {r : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)} (hrG : r ∈ G) (hr : r.IsReflection) :
    G.commutatorSubgroup ≠ G := fun hself ↦ by
  have hs : r ∈ G.commutatorSubgroup.reflections := ⟨hself.symm ▸ hrG, hr⟩
  rw [Subgroup.reflections_commutatorSubgroup_eq_empty hU] at hs; exact hs

private lemma orth_fixed {d : ℕ} {G : Subgroup ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))}
    {a : Fin d → ℂ} {ξ : ℂˣ} (ha : a ≠ 0) (hξ : ξ ≠ 1) (hr : rootReflection a ξ ∈ G)
    {x : Fin d → ℂ} (hx : x ∈ G.fixedSubmodule) : inner ℂ a x = 0 :=
  inner_eq_zero_of_mem_fixedSubmodule_of_rootReflection_mem ha hξ hr hx

private lemma conj_mem_orbits {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (G : Subgroup (V ≃ₗ[K] V)) {ι : Type*} (R : ι → Subgroup (V ≃ₗ[K] V))
    (j : ι) {s t : V ≃ₗ[K] V} (hsG : s ∈ G) (htG : t ∈ G) (hsR : s ∈ R j)
    (hconj : (s * t) * s * (s * t)⁻¹ = t) : t ∈ subgroupOfOrbits G R :=
  hconj ▸ conj_le_subgroupOfOrbits G R j (G.mul_mem hsG htG) ⟨s, hsR, rfl⟩

end ExceptionalHelpers

section HessianGroupG26Realization

/-- First generating root vector $a_1^{(26)} = (1, 0, 0) \in \mathbb{C}^3$ of $G_{26}$. -/
@[expose] def g26Root1 : Fin 3 → ℂ := ![1, 0, 0]

/-- Definitional expansion of `g26Root1`. -/
theorem g26Root1_def : g26Root1 = ![1, 0, 0] := rfl

/-- Second generating root vector $a_2^{(26)} = (1, -1, 0) \in \mathbb{C}^3$ of $G_{26}$. -/
@[expose] def g26Root2 : Fin 3 → ℂ := ![1, -1, 0]

/-- Definitional expansion of `g26Root2`. -/
theorem g26Root2_def : g26Root2 = ![1, -1, 0] := rfl

/-- Third generating root vector $a_3^{(26)} = (0, 1, -1) \in \mathbb{C}^3$ of $G_{26}$. -/
@[expose] def g26Root3 : Fin 3 → ℂ := ![0, 1, -1]

/-- Definitional expansion of `g26Root3`. -/
theorem g26Root3_def : g26Root3 = ![0, 1, -1] := rfl

/-- Fourth generating root vector $a_4^{(26)} = (1, 1, 1) \in \mathbb{C}^3$ of $G_{26}$. -/
@[expose] def g26Root4 : Fin 3 → ℂ := ![1, 1, 1]

/-- Definitional expansion of `g26Root4`. -/
theorem g26Root4_def : g26Root4 = ![1, 1, 1] := rfl

@[simp] theorem g26Root1_ne_zero : g26Root1 ≠ 0 := ne_of_apply_ne (· 0) one_ne_zero

@[simp] theorem g26Root2_ne_zero : g26Root2 ≠ 0 := ne_of_apply_ne (· 0) one_ne_zero

@[simp] theorem g26Root3_ne_zero : g26Root3 ≠ 0 := ne_of_apply_ne (· 1) one_ne_zero

@[simp] theorem g26Root4_ne_zero : g26Root4 ≠ 0 := ne_of_apply_ne (· 0) one_ne_zero

@[simp] theorem inner_g26Root1 (v : Fin 3 → ℂ) : inner ℂ g26Root1 v = v 0 := by
  simp [g26Root1, inner_fin_apply, Fin.sum_univ_three]

@[simp] theorem inner_g26Root2 (v : Fin 3 → ℂ) : inner ℂ g26Root2 v = v 0 - v 1 := by
  simp [g26Root2, inner_fin_apply, Fin.sum_univ_three, ← sub_eq_add_neg]

@[simp] theorem inner_g26Root3 (v : Fin 3 → ℂ) : inner ℂ g26Root3 v = v 1 - v 2 := by
  simp [g26Root3, inner_fin_apply, Fin.sum_univ_three, ← sub_eq_add_neg]

@[simp] theorem inner_g26Root4 (v : Fin 3 → ℂ) : inner ℂ g26Root4 v = v 0 + v 1 + v 2 := by
  simp [g26Root4, inner_fin_apply, Fin.sum_univ_three]

/-- First generating root reflection $r_1 = r_{a_1^{(26)}, \omega_3}$ of order $3$ for $G_{26}$. -/
@[expose] noncomputable def g26Refl1 : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  rootReflection g26Root1 (primRootUnits 3)

/-- Definitional expansion of `g26Refl1`. -/
theorem g26Refl1_def : g26Refl1 = rootReflection g26Root1 (primRootUnits 3) := rfl

/-- Second generating root reflection $P_{(12)} = r_{a_2^{(26)}, -1}$ of order $2$ for $G_{26}$. -/
@[expose] noncomputable def g26Refl2 : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  rootReflection g26Root2 (-1)

/-- Definitional expansion of `g26Refl2`. -/
theorem g26Refl2_def : g26Refl2 = rootReflection g26Root2 (-1) := rfl

/-- Third generating root reflection $P_{(23)} = r_{a_3^{(26)}, -1}$ of order $2$ for $G_{26}$. -/
@[expose] noncomputable def g26Refl3 : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  rootReflection g26Root3 (-1)

/-- Definitional expansion of `g26Refl3`. -/
theorem g26Refl3_def : g26Refl3 = rootReflection g26Root3 (-1) := rfl

/-- Fourth generating root reflection $r_2 = r_{a_4^{(26)}, \omega_3}$ of order $3$ for $G_{26}$. -/
@[expose] noncomputable def g26Refl4 : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  rootReflection g26Root4 (primRootUnits 3)

/-- Definitional expansion of `g26Refl4`. -/
theorem g26Refl4_def : g26Refl4 = rootReflection g26Root4 (primRootUnits 3) := rfl

private lemma rootReflection_g26Root1_apply (ξ : ℂˣ) (v : Fin 3 → ℂ) :
    rootReflection g26Root1 ξ v = ![(ξ : ℂ) * v 0, v 1, v 2] := by
  rw [rootReflection_apply, inner_g26Root1, inner_g26Root1]
  ext i; fin_cases i <;> (dsimp [g26Root1]; ring)

private lemma rootReflection_g26Root2_apply (ξ : ℂˣ) (v : Fin 3 → ℂ) :
    rootReflection g26Root2 ξ v = ![v 0 - (v 0 - v 1) * 2⁻¹ * (1 - (ξ : ℂ)),
      v 1 + (v 0 - v 1) * 2⁻¹ * (1 - (ξ : ℂ)), v 2] := by
  rw [rootReflection_apply, inner_g26Root2, inner_g26Root2]
  ext i; fin_cases i <;> (dsimp [g26Root2]; ring)

@[simp] theorem g26Refl1_apply (v : Fin 3 → ℂ) :
    g26Refl1 v = ![primRootComplex 3 * v 0, v 1, v 2] := by
  rw [g26Refl1_def, rootReflection_g26Root1_apply, val_primRootUnits]

@[simp] theorem g26Refl2_apply (v : Fin 3 → ℂ) : g26Refl2 v = ![v 1, v 0, v 2] := by
  rw [g26Refl2_def, rootReflection_g26Root2_apply]
  ext i; fin_cases i <;> first | rfl | (dsimp; ring)

@[simp] theorem g26Refl3_apply (v : Fin 3 → ℂ) : g26Refl3 v = ![v 0, v 2, v 1] := by
  rw [g26Refl3_def, rootReflection_apply, inner_g26Root3, inner_g26Root3]
  ext i; fin_cases i <;> (dsimp [g26Root3]; ring)

@[simp] theorem g26Refl4_apply (v : Fin 3 → ℂ) : g26Refl4 v =
    ![v 0 - (v 0 + v 1 + v 2) * 3⁻¹ * (1 - primRootComplex 3),
      v 1 - (v 0 + v 1 + v 2) * 3⁻¹ * (1 - primRootComplex 3),
      v 2 - (v 0 + v 1 + v 2) * 3⁻¹ * (1 - primRootComplex 3)] := by
  rw [g26Refl4_def, rootReflection_apply, inner_g26Root4, inner_g26Root4, val_primRootUnits]
  ext i; fin_cases i <;> (dsimp [g26Root4]; ring)

@[simp] theorem det_g26Refl1 : LinearEquiv.det g26Refl1 = primRootUnits 3 :=
  det_rootReflection g26Root1_ne_zero _

@[simp] theorem det_g26Refl2 : LinearEquiv.det g26Refl2 = -1 :=
  det_rootReflection g26Root2_ne_zero _

@[simp] theorem det_g26Refl3 : LinearEquiv.det g26Refl3 = -1 :=
  det_rootReflection g26Root3_ne_zero _

@[simp] theorem det_g26Refl4 : LinearEquiv.det g26Refl4 = primRootUnits 3 :=
  det_rootReflection g26Root4_ne_zero _

@[simp] theorem orderOf_g26Refl1 : orderOf g26Refl1 = 3 := ord_refl_w3 g26Root1_ne_zero

@[simp] theorem orderOf_g26Refl2 : orderOf g26Refl2 = 2 := ord_refl_neg1 g26Root2_ne_zero

@[simp] theorem orderOf_g26Refl3 : orderOf g26Refl3 = 2 := ord_refl_neg1 g26Root3_ne_zero

@[simp] theorem orderOf_g26Refl4 : orderOf g26Refl4 = 3 := ord_refl_w3 g26Root4_ne_zero

/-- Four-element generating set $\{r_1, P_{(12)}, P_{(23)}, r_2\}$ of the Hessian group $G_{26}$. -/
noncomputable def groupG26GeneratingSet : Set ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :=
  {g26Refl1, g26Refl2, g26Refl3, g26Refl4}

/-- Definitional expansion of `groupG26GeneratingSet`. -/
theorem groupG26GeneratingSet_def :
    groupG26GeneratingSet = {g26Refl1, g26Refl2, g26Refl3, g26Refl4} := by rfl

@[simp, grind =] theorem mem_groupG26GeneratingSet {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)} :
    g ∈ groupG26GeneratingSet ↔ g = g26Refl1 ∨ g = g26Refl2 ∨ g = g26Refl3 ∨ g = g26Refl4 :=
  by rfl

/-- Concrete rank-$3$ Hessian reflection group $G_{26} \le \mathrm{GL}_3(\mathbb{C})$. -/
noncomputable def groupG26 : Subgroup ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :=
  Subgroup.closure groupG26GeneratingSet

/-- Definitional expansion of `groupG26`. -/
theorem groupG26_def : groupG26 = Subgroup.closure groupG26GeneratingSet := by rfl

@[simp] theorem g26Refl1_mem_groupG26 : g26Refl1 ∈ groupG26 := Subgroup.subset_closure (Or.inl rfl)

@[simp] theorem g26Refl2_mem_groupG26 : g26Refl2 ∈ groupG26 := Subgroup.subset_closure (by simp)

@[simp] theorem g26Refl3_mem_groupG26 : g26Refl3 ∈ groupG26 := Subgroup.subset_closure (by simp)

@[simp] theorem g26Refl4_mem_groupG26 : g26Refl4 ∈ groupG26 := Subgroup.subset_closure (by simp)

/-- Membership characterization for `groupG26 ≤ H` in terms of the four generating reflections. -/
@[grind =] theorem groupG26_le_iff {H : Subgroup ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))} :
    groupG26 ≤ H ↔ g26Refl1 ∈ H ∧ g26Refl2 ∈ H ∧ g26Refl3 ∈ H ∧ g26Refl4 ∈ H := by
  simp [groupG26_def, groupG26GeneratingSet_def, Set.insert_subset_iff]

/-- `groupG26GeneratingSet` is a reflection generating set for `groupG26`. -/
theorem isReflectionGeneratingSet_groupG26 :
    groupG26.IsReflectionGeneratingSet groupG26GeneratingSet := by
  refine ⟨fun g hg ↦ ?_, rfl⟩; rcases mem_groupG26GeneratingSet.mp hg with rfl | rfl | rfl | rfl
  exacts [isReflection_rootReflection_primRootUnits g26Root1_ne_zero (by decide),
    isReflection_rootReflection_neg_one g26Root2_ne_zero,
    isReflection_rootReflection_neg_one g26Root3_ne_zero,
    isReflection_rootReflection_primRootUnits g26Root4_ne_zero (by decide)]

/-- `groupG26` is a complex reflection group on $\mathbb{C}^3$. -/
theorem isReflectionGroup_groupG26 : groupG26.IsReflectionGroup :=
  isReflectionGeneratingSet_groupG26.isReflectionGroup

/-- Every element of `groupG26` is unitary on $\mathbb{C}^3$. -/
theorem isUnitary_of_mem_groupG26 {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)} (hg : g ∈ groupG26) :
    g.IsUnitary := by
  rw [groupG26_def] at hg; refine isUnitary_of_mem_closure (fun s hs ↦ ?_) hg
  rcases mem_groupG26GeneratingSet.mp hs with rfl | rfl | rfl | rfl
  exacts [isUnitary_rootReflection_primRootUnits g26Root1 (by decide),
    isUnitary_rootReflection_neg_one g26Root2, isUnitary_rootReflection_neg_one g26Root3,
    isUnitary_rootReflection_primRootUnits g26Root4 (by decide)]

/-- `groupG26` is a proper subgroup of $\mathrm{GL}_3(\mathbb{C})$. -/
theorem groupG26_ne_top : groupG26 ≠ ⊤ :=
  ne_top_of_forall_isUnitary fun _ hg ↦ isUnitary_of_mem_groupG26 hg

/-- The pointwise fixed submodule of `groupG26` on $\mathbb{C}^3$ is $\bot$. -/
@[simp] theorem fixedSubmodule_groupG26_eq_bot : groupG26.fixedSubmodule = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  have hw1 := (isPrimitiveRoot_primRootUnits (by decide : (3 : ℕ) ≠ 0)).ne_one (by decide)
  have h1 := inner_g26Root1 x ▸ orth_fixed g26Root1_ne_zero hw1 g26Refl1_mem_groupG26 hx
  have h2 := inner_g26Root2 x ▸ orth_fixed g26Root2_ne_zero neg1_ne1 g26Refl2_mem_groupG26 hx
  have h3 := inner_g26Root3 x ▸ orth_fixed g26Root3_ne_zero neg1_ne1 g26Refl3_mem_groupG26 hx
  ext i; fin_cases i
  · exact h1
  · dsimp; linear_combination h1 - h2
  · dsimp; linear_combination h1 - h2 - h3

/-- `groupG26` has full reflection rank $3$ on $\mathbb{C}^3$. -/
@[simp] theorem reflectionRank_groupG26 : groupG26.reflectionRank = 3 := by
  rw [Subgroup.reflectionRank_eq_sub, fixedSubmodule_groupG26_eq_bot, finrank_bot,
    Module.finrank_fin_fun]

end HessianGroupG26Realization

section HessianGroupG26Abelianization

/-- Representative roots $(a_2^{(26)}, a_1^{(26)})$ for the two reflection orbits of $G_{26}$. -/
@[expose] def g26OrbitRoot : Fin 2 → (Fin 3 → ℂ) := ![g26Root2, g26Root1]

@[simp] theorem g26OrbitRoot_zero : g26OrbitRoot 0 = g26Root2 := rfl

@[simp] theorem g26OrbitRoot_one : g26OrbitRoot 1 = g26Root1 := rfl

/-- Both representative orbit roots of `groupG26` are nonzero. -/
theorem g26OrbitRoot_ne_zero (j : Fin 2) : g26OrbitRoot j ≠ 0 := by
  fin_cases j <;> [exact g26Root2_ne_zero; exact g26Root1_ne_zero]

/-- Representative reflection generators $(P_{(12)}, r_1)$ for the two orbits of $G_{26}$. -/
noncomputable def g26OrbitGen : Fin 2 → ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :=
  ![g26Refl2, g26Refl1]

@[simp] theorem g26OrbitGen_zero : g26OrbitGen 0 = g26Refl2 := by rfl

@[simp] theorem g26OrbitGen_one : g26OrbitGen 1 = g26Refl1 := by rfl

/-- Representative root multipliers $(-1, \omega_3)$ for the two orbits of $G_{26}$. -/
noncomputable def g26OrbitScalar : Fin 2 → ℂˣ := ![-1, primRootUnits 3]

@[simp] theorem g26OrbitScalar_zero : g26OrbitScalar 0 = -1 := by rfl

@[simp] theorem g26OrbitScalar_one : g26OrbitScalar 1 = primRootUnits 3 := by rfl

/-- Each orbit generator of `groupG26` is the root reflection along `g26OrbitRoot`. -/
theorem rootReflection_g26OrbitRoot_g26OrbitScalar (j : Fin 2) :
    rootReflection (g26OrbitRoot j) (g26OrbitScalar j) = g26OrbitGen j := by fin_cases j <;> rfl

/-- Braid identity $(P_{(12)} P_{(23)}) P_{(12)} = P_{(23)} (P_{(12)} P_{(23)})$ in $G_{26}$. -/
theorem g26Refl2_mul_g26Refl3_mul_g26Refl2 :
    (g26Refl2 * g26Refl3) * g26Refl2 = g26Refl3 * (g26Refl2 * g26Refl3) := by
  ext v i : 2; simp only [mul_apply_eq_comp, g26Refl2_apply, g26Refl3_apply]; fin_cases i <;> rfl

private lemma conj_g26Refl2_g26Refl3 :
    (g26Refl2 * g26Refl3) * g26Refl2 * (g26Refl2 * g26Refl3)⁻¹ = g26Refl3 :=
  mul_inv_eq_iff_eq_mul.mpr g26Refl2_mul_g26Refl3_mul_g26Refl2

/-- Braid identity $(r_1 r_2) r_1 = r_2 (r_1 r_2)$ between the order-$3$ generators of $G_{26}$. -/
theorem g26Refl1_mul_g26Refl4_mul_g26Refl1 :
    (g26Refl1 * g26Refl4) * g26Refl1 = g26Refl4 * (g26Refl1 * g26Refl4) := by
  ext v i : 2; simp only [mul_apply_eq_comp, g26Refl1_apply, g26Refl4_apply]; fin_cases i
  · dsimp; linear_combination ((2 * v 0 - v 1 - v 2) / 9) * primRootComplex_three_cubed
  · dsimp; linear_combination (-(v 0 + v 1 + v 2) / 9) * primRootComplex_three_cubed
  · dsimp; linear_combination (-(v 0 + v 1 + v 2) / 9) * primRootComplex_three_cubed

private lemma conj_g26Refl1_g26Refl4 :
    (g26Refl1 * g26Refl4) * g26Refl1 * (g26Refl1 * g26Refl4)⁻¹ = g26Refl4 :=
  mul_inv_eq_iff_eq_mul.mpr g26Refl1_mul_g26Refl4_mul_g26Refl1

/-- Hesse cubic covariant $\Phi_{26}(v) = (v_0^3 + v_1^3 + v_2^3, v_0 v_1 v_2)$. -/
@[expose] def g26CubicMap (v : Fin 3 → ℂ) : Fin 2 → ℂ :=
  ![v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3, v 0 * v 1 * v 2]

/-- Definitional expansion of `g26CubicMap`. -/
theorem g26CubicMap_def (v : Fin 3 → ℂ) :
    g26CubicMap v = ![v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3, v 0 * v 1 * v 2] := rfl

@[simp, grind =] theorem g26CubicMap_apply_zero (v : Fin 3 → ℂ) :
    g26CubicMap v 0 = v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 := rfl

@[simp, grind =] theorem g26CubicMap_apply_one (v : Fin 3 → ℂ) :
    g26CubicMap v 1 = v 0 * v 1 * v 2 := rfl

/-- Induced linear action $A_{26}(g)$ on $\mathbb{C}^2$ for `g26CubicMap`. -/
@[expose] def g26CubicAction (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (x 0 - 3 * x 1) • g26CubicMap (g ![0, 0, 1]) + x 1 • g26CubicMap (g ![1, 1, 1])

/-- Definitional expansion of `g26CubicAction`. -/
theorem g26CubicAction_def (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (x : Fin 2 → ℂ) :
    g26CubicAction g x =
      (x 0 - 3 * x 1) • g26CubicMap (g ![0, 0, 1]) + x 1 • g26CubicMap (g ![1, 1, 1]) := rfl

/-- Every $g \in G_{26}$ intertwines $\Phi_{26}$ with $A_{26}(g)$. -/
theorem g26CubicMap_apply_of_mem_groupG26 {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
    (hg : g ∈ groupG26) (v : Fin 3 → ℂ) :
    g26CubicMap (g v) = g26CubicAction g (g26CubicMap v) := by
  refine covariant_intertwine_of_mem_closure ![0, 0, 1] ![1, 1, 1] (-3)
    (by ext i; fin_cases i <;> norm_num [g26CubicMap])
    (by ext i; fin_cases i <;> norm_num [g26CubicMap])
    (fun h x ↦ by rw [g26CubicAction_def]; ring_nf)
    (fun s hs ↦ by rcases mem_groupG26GeneratingSet.mp hs with rfl | rfl | rfl | rfl <;> simp)
    (fun s hs w ↦ ?_) hg v
  rcases mem_groupG26GeneratingSet.mp hs with rfl | rfl | rfl | rfl
  · ext i; simp only [g26CubicAction_def, g26Refl1_apply]; fin_cases i
    · dsimp [g26CubicMap]
      linear_combination (w 0 ^ 3 - w 0 * w 1 * w 2) * primRootComplex_three_cubed
    · dsimp [g26CubicMap]; ring
  · ext i; simp only [g26CubicAction_def, g26Refl2_apply]
    fin_cases i <;> (dsimp [g26CubicMap]; ring)
  · ext i; simp only [g26CubicAction_def, g26Refl3_apply]
    fin_cases i <;> (dsimp [g26CubicMap]; ring)
  · ext i; simp only [g26CubicAction_def, g26Refl4_apply]; fin_cases i
    · dsimp [g26CubicMap]; linear_combination (((w 0 + w 1 + w 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
        (w 0 ^ 3 + w 1 ^ 3 + w 2 ^ 3) - 6 * w 0 * w 1 * w 2) / 3) * primRootComplex_three_cubed
    · dsimp [g26CubicMap]; linear_combination (((w 0 + w 1 + w 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
        (w 0 ^ 3 + w 1 ^ 3 + w 2 ^ 3) - 6 * w 0 * w 1 * w 2) / 9) * primRootComplex_three_cubed

/-- Pointwise stabilizer subgroup of `g26CubicMap` in $\mathrm{GL}_3(\mathbb{C})$. -/
def g26CubicFixSubgroup : Subgroup ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :=
  covariantFixSubgroup g26CubicMap

/-- Definitional expansion of `g26CubicFixSubgroup`. -/
theorem g26CubicFixSubgroup_def : g26CubicFixSubgroup = covariantFixSubgroup g26CubicMap := by rfl

/-- Membership characterization for `g26CubicFixSubgroup`. -/
@[grind =] theorem mem_g26CubicFixSubgroup_iff {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)} :
    g ∈ g26CubicFixSubgroup ↔ ∀ v, g26CubicMap (g v) = g26CubicMap v := by rfl

private lemma conj_mem_g26CubicFixSubgroup {g k : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
    (hg : g ∈ groupG26) (hk : k ∈ g26CubicFixSubgroup) : g * k * g⁻¹ ∈ g26CubicFixSubgroup :=
  conj_mem_covariantFixSubgroup (g26CubicMap_apply_of_mem_groupG26 hg) hk

private lemma rootReflection_g26Root2_mem_g26CubicFixSubgroup {ξ : unitary ℂ}
    (hsG : rootReflection g26Root2 (Unitary.toUnits ξ) ∈ groupG26) :
    rootReflection g26Root2 (Unitary.toUnits ξ) ∈ g26CubicFixSubgroup := fun v ↦ by
  rw [g26CubicMap_apply_of_mem_groupG26 hsG v, g26CubicAction_def,
    show rootReflection g26Root2 (Unitary.toUnits ξ) ![0, 0, 1] = ![0, 0, 1] by
      rw [rootReflection_g26Root2_apply]; ext i; fin_cases i <;> simp,
    show rootReflection g26Root2 (Unitary.toUnits ξ) ![1, 1, 1] = ![1, 1, 1] by
      rw [rootReflection_g26Root2_apply]; ext i; fin_cases i <;> simp]
  ext i; fin_cases i <;> (dsimp [g26CubicMap]; ring)

/-- The $G_{26}$-orbit normal closure of $R_{a_2^{(26)}, G_{26}}$ lies in `g26CubicFixSubgroup`. -/
theorem singleOrbit_groupG26_zero_le_g26CubicFixSubgroup :
    (⨆ g : groupG26, (rootReflectionSubgroup groupG26 g26Root2).map
      (MulAut.conj g.1).toMonoidHom) ≤ g26CubicFixSubgroup := by
  rw [iSup_le_iff]; rintro ⟨g, hg⟩ _ ⟨_, ⟨hsG, ξ, rfl⟩, rfl⟩
  exact conj_mem_g26CubicFixSubgroup hg (rootReflection_g26Root2_mem_g26CubicFixSubgroup hsG)

/-- The commutator $[r_1, r_2]$ does not fix $\Phi_{26}$. -/
theorem commutatorElement_g26Refl1_g26Refl4_notMem_g26CubicFixSubgroup :
    ⁅g26Refl1, g26Refl4⁆ ∉ g26CubicFixSubgroup := fun hmem ↦ by
  have hv := mem_g26CubicFixSubgroup_iff.mp hmem (g26Refl4 (g26Refl1 ![0, 0, 1]))
  rw [commutator_apply_mul] at hv; have h1 := congr_fun hv 1
  simp only [g26Refl1_apply, g26Refl4_apply, g26CubicMap_apply_one] at h1; dsimp at h1
  exact one_ne_zero (by linear_combination primRootComplex_three_add_sq -
    (primRootComplex 3 + 1) * (3 * h1 -
      ((primRootComplex 3) ^ 2 - 2 * primRootComplex 3 - 2) * 9⁻¹ *
        primRootComplex_three_add_sq) : (1 : ℂ) = 0)

/-- The commutator subgroup $[G_{26}, G_{26}]$ is nontrivial. -/
theorem commutatorSubgroup_groupG26_ne_bot : groupG26.commutatorSubgroup ≠ ⊥ :=
  commutatorSubgroup_ne_bot_of_notMem g26Refl1_mem_groupG26 g26Refl4_mem_groupG26
    commutatorElement_g26Refl1_g26Refl4_notMem_g26CubicFixSubgroup

/-- The commutator subgroup $[G_{26}, G_{26}]$ is a proper subgroup of $G_{26}$. -/
theorem commutatorSubgroup_groupG26_ne_self : groupG26.commutatorSubgroup ≠ groupG26 :=
  commutatorSubgroup_ne_self_of_isUnitary (fun _ hg ↦ isUnitary_of_mem_groupG26 hg)
    g26Refl1_mem_groupG26 (isReflection_rootReflection_primRootUnits g26Root1_ne_zero (by decide))

/-- $[G_{26}, G_{26}]$ is normal in $G_{26}$. -/
theorem commutatorSubgroup_groupG26_isNormalIn : groupG26.commutatorSubgroup.IsNormalIn groupG26 :=
  groupG26.commutatorSubgroup_isNormalIn

/-- $[G_{26}, G_{26}]$ contains no reflections. -/
theorem reflections_commutatorSubgroup_groupG26_eq_empty :
    groupG26.commutatorSubgroup.reflections = ∅ :=
  Subgroup.reflections_commutatorSubgroup_eq_empty fun _ hg ↦ isUnitary_of_mem_groupG26 hg

/-- $R_{a_2^{(26)}, G_{26}} = \langle P_{(12)} \rangle$. -/
theorem rootReflectionSubgroup_g26Root2 :
    rootReflectionSubgroup groupG26 g26Root2 = Subgroup.zpowers g26Refl2 :=
  rootReflectionSubgroup_eq_zpowers_neg_one g26Refl2_mem_groupG26 fun ξ hsG ↦ by
    have h100 := congr_fun (mem_g26CubicFixSubgroup_iff.mp
      (rootReflection_g26Root2_mem_g26CubicFixSubgroup hsG) ![1, 0, 0]) 0
    rw [rootReflection_g26Root2_apply, Unitary.val_toUnits_apply] at h100
    dsimp [g26CubicMap] at h100
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Unitary.val_toUnits_apply, Units.val_one]
      linear_combination (4 / 3 : ℂ) * h100)

/-- $R_{a_1^{(26)}, G_{26}} = \langle r_1 \rangle$. -/
theorem rootReflectionSubgroup_g26Root1 :
    rootReflectionSubgroup groupG26 g26Root1 = Subgroup.zpowers g26Refl1 := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rintro _ ⟨hsG, ξ, rfl⟩
    refine rootReflection_mem_of_cubed_eq_one (Subgroup.mem_zpowers g26Refl1) ?_
    have h100 := congr_fun (g26CubicMap_apply_of_mem_groupG26 hsG ![1, 0, 0]) 0
    have h001 : rootReflection g26Root1 (Unitary.toUnits ξ) ![0, 0, 1] = ![0, 0, 1] := by
      rw [rootReflection_g26Root1_apply]; ext i; fin_cases i <;> simp
    rw [g26CubicAction_def, h001, rootReflection_g26Root1_apply, rootReflection_g26Root1_apply,
      Unitary.val_toUnits_apply] at h100; dsimp [g26CubicMap] at h100
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Unitary.val_toUnits_apply, Units.val_one]
      linear_combination h100)
  · rw [mem_rootReflectionSubgroup_iff]
    have hnorm : ‖primRootComplex 3‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one primRootComplex_three_cubed (by decide)
    have hstar : star (primRootComplex 3) * primRootComplex 3 = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    exact ⟨g26Refl1_mem_groupG26, ⟨primRootComplex 3, Unitary.mem_iff.mpr
      ⟨hstar, mul_comm (star (primRootComplex 3)) (primRootComplex 3) ▸ hstar⟩⟩,
      congr_arg _ (Units.ext rfl)⟩

/-- $|R_{a_2^{(26)}, G_{26}}| = 2$. -/
theorem natCard_rootReflectionSubgroup_g26Root2 :
    Nat.card (rootReflectionSubgroup groupG26 g26Root2) = 2 := by
  rw [rootReflectionSubgroup_g26Root2, Nat.card_zpowers, orderOf_g26Refl2]

/-- $|R_{a_1^{(26)}, G_{26}}| = 3$. -/
theorem natCard_rootReflectionSubgroup_g26Root1 :
    Nat.card (rootReflectionSubgroup groupG26 g26Root1) = 3 := by
  rw [rootReflectionSubgroup_g26Root1, Nat.card_zpowers, orderOf_g26Refl1]

/-- Orbit root subgroup $R_{a_j, G_{26}} = \langle g_j \rangle$ for $j \in \mathrm{Fin}\,2$. -/
theorem rootReflectionSubgroup_g26OrbitRoot (j : Fin 2) :
    rootReflectionSubgroup groupG26 (g26OrbitRoot j) = Subgroup.zpowers (g26OrbitGen j) := by
  fin_cases j <;> [exact rootReflectionSubgroup_g26Root2; exact rootReflectionSubgroup_g26Root1]

private lemma g26OrbitGen_mem_rootReflectionSubgroup (j : Fin 2) :
    g26OrbitGen j ∈ rootReflectionSubgroup groupG26 (g26OrbitRoot j) := by
  rw [rootReflectionSubgroup_g26OrbitRoot]; exact Subgroup.mem_zpowers _

/-- `groupG26` lies in the $G_{26}$-orbit normal closure of its two orbit root subgroups. -/
theorem groupG26_le_subgroupOfOrbits :
    groupG26 ≤ subgroupOfOrbits groupG26
      fun j ↦ rootReflectionSubgroup groupG26 (g26OrbitRoot j) :=
  groupG26_le_iff.mpr ⟨le_subgroupOfOrbits _ _ 1 (g26OrbitGen_mem_rootReflectionSubgroup 1),
    le_subgroupOfOrbits _ _ 0 (g26OrbitGen_mem_rootReflectionSubgroup 0),
    conj_mem_orbits groupG26 _ 0 g26Refl2_mem_groupG26 g26Refl3_mem_groupG26
      (g26OrbitGen_mem_rootReflectionSubgroup 0) conj_g26Refl2_g26Refl3,
    conj_mem_orbits groupG26 _ 1 g26Refl1_mem_groupG26 g26Refl4_mem_groupG26
      (g26OrbitGen_mem_rootReflectionSubgroup 1) conj_g26Refl1_g26Refl4⟩

/-- Separating characters $\chi_0^{(26)} = \det^3$ and $\chi_1^{(26)} = \det^4$ on `groupG26`. -/
noncomputable def g26ScalarChar (j : Fin 2) : groupG26 →* ℂˣ :=
  (powMonoidHom (if j = 0 then 3 else 4)).comp groupG26.detHom

/-- Definitional expansion of `g26ScalarChar`. -/
theorem g26ScalarChar_def (j : Fin 2) :
    g26ScalarChar j = (powMonoidHom (if j = 0 then 3 else 4)).comp groupG26.detHom := by rfl

@[simp, grind =] theorem g26ScalarChar_apply (j : Fin 2) (g : groupG26) :
    g26ScalarChar j g = LinearEquiv.det (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) ^
      (if j = 0 then 3 else 4) := by rfl

/-- `g26ScalarChar` separates the two representative orbit generators of `groupG26`. -/
theorem g26ScalarChar_g26OrbitGen (i j : Fin 2) (hi : g26OrbitGen i ∈ groupG26) :
    g26ScalarChar j ⟨g26OrbitGen i, hi⟩ = if i = j then g26OrbitScalar j else 1 := by
  fin_cases i <;> fin_cases j
  · simp [pow_succ (-1 : ℂˣ) 2]
  · simp [pow_succ (-1 : ℂˣ) 3, pow_succ (-1 : ℂˣ) 2]
  · simp [primRootUnits_three_cubed]
  · simp [pow_succ (primRootUnits 3) 3, primRootUnits_three_cubed]

/-- `g26ScalarChar j` sends every $g \in G_{26}$ into $R_{a_j, G_{26}}$. -/
theorem rootReflection_g26ScalarChar_mem (j : Fin 2) (g : groupG26) :
    rootReflection (g26OrbitRoot j) (g26ScalarChar j g) ∈
      rootReflectionSubgroup groupG26 (g26OrbitRoot j) := by
  have hw6 : (primRootUnits 3) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, primRootUnits_three_cubed, one_pow]
  have hn6 : (-1 : ℂˣ) ^ 6 = 1 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, neg1_sq, one_pow]
  have hdet6 : LinearEquiv.det g.1 ^ 6 = 1 :=
    pow_map_eq_one_of_forall_mem_closure groupG26_def groupG26.detHom 6 (fun s hs ↦ by
      rcases mem_groupG26GeneratingSet.mp hs with rfl | rfl | rfl | rfl <;> simp [hw6, hn6]) g
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · exact rootReflection_mem_of_sq_eq_one (g26OrbitGen_mem_rootReflectionSubgroup 0)
      (by rw [g26ScalarChar_apply]; dsimp; rw [← pow_mul, hdet6])
  · exact rootReflection_mem_of_cubed_eq_one (g26OrbitGen_mem_rootReflectionSubgroup 1)
      (by rw [g26ScalarChar_apply]; dsimp
          rw [← pow_mul, show 4 * 3 = 6 * 2 from rfl, pow_mul, hdet6, one_pow])

/-- Orbit-separating homomorphism $\hat{\chi}_j : G_{26} \to R_{a_j, G_{26}}$. -/
noncomputable def g26OrbitHom (j : Fin 2) :
    groupG26 →* rootReflectionSubgroup groupG26 (g26OrbitRoot j) :=
  orbitHomOfScalarChar (g26OrbitRoot j) (g26ScalarChar j) (rootReflection_g26ScalarChar_mem j)

/-- Definitional expansion of `g26OrbitHom`. -/
theorem g26OrbitHom_def (j : Fin 2) : g26OrbitHom j =
    orbitHomOfScalarChar (g26OrbitRoot j) (g26ScalarChar j) (rootReflection_g26ScalarChar_mem j) :=
  by rfl

@[simp, grind =] theorem coe_g26OrbitHom_apply (j : Fin 2) (g : groupG26) :
    (g26OrbitHom j g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) =
      rootReflection (g26OrbitRoot j) (g26ScalarChar j g) := by rfl

/-- $(G_{26}, a^{\mathrm{orb}}_{26})$ has independent orbit abelianization. -/
theorem hasIndependentOrbitAbelianization_groupG26 :
    HasIndependentOrbitAbelianization groupG26 g26OrbitRoot :=
  hasIndependentOrbitAbelianization_of_zpowers_scalarChar groupG26 g26OrbitRoot g26OrbitGen
    g26OrbitScalar rootReflection_g26OrbitRoot_g26OrbitScalar rootReflectionSubgroup_g26OrbitRoot
    groupG26_le_subgroupOfOrbits g26ScalarChar rootReflection_g26ScalarChar_mem
    g26ScalarChar_g26OrbitGen

/-- Canonical isomorphism $\prod_j R_{a_j, G_{26}} \simeq^* G_{26}^{\mathrm{ab}}$. -/
noncomputable def g26AbelianizationMulEquiv :
    (∀ j : Fin 2,
      rootReflectionSubgroup groupG26 (g26OrbitRoot j)) ≃* Group.Abelianization groupG26 :=
  orbitProductMulEquivAbelianization groupG26 g26OrbitRoot
    hasIndependentOrbitAbelianization_groupG26

/-- Definitional expansion of `g26AbelianizationMulEquiv`. -/
theorem g26AbelianizationMulEquiv_def : g26AbelianizationMulEquiv =
    orbitProductMulEquivAbelianization groupG26 g26OrbitRoot
      hasIndependentOrbitAbelianization_groupG26 := by rfl

@[simp, grind =] theorem g26AbelianizationMulEquiv_apply
    (s : ∀ j : Fin 2, rootReflectionSubgroup groupG26 (g26OrbitRoot j)) :
    g26AbelianizationMulEquiv s = orbitProductToAbelianization groupG26 g26OrbitRoot s := by rfl

@[simp] theorem g26AbelianizationMulEquiv_symm_rootReflectionToAbelianization
    (j : Fin 2) (s : rootReflectionSubgroup groupG26 (g26OrbitRoot j)) :
    g26AbelianizationMulEquiv.symm (rootReflectionToAbelianization groupG26 (g26OrbitRoot j) s) =
      Pi.mulSingle j s :=
  orbitProductMulEquivAbelianization_symm_rootReflectionToAbelianization groupG26 g26OrbitRoot
    hasIndependentOrbitAbelianization_groupG26 j s

/-- $|R_{a^{\mathrm{orb}}_{26, j}, G_{26}}|$ equals $2$ at $j = 0$ and $3$ at $j = 1$. -/
theorem natCard_rootReflectionSubgroup_g26OrbitRoot (j : Fin 2) :
    Nat.card (rootReflectionSubgroup groupG26 (g26OrbitRoot j)) = (![2, 3] : Fin 2 → ℕ) j := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  exacts [natCard_rootReflectionSubgroup_g26Root2, natCard_rootReflectionSubgroup_g26Root1]

/-- $|G_{26}^{\mathrm{ab}}| = 6$. -/
theorem natCard_abelianization_groupG26 : Nat.card (Group.Abelianization groupG26) = 6 := by
  rw [natCard_abelianization_eq_prod groupG26 g26OrbitRoot
    hasIndependentOrbitAbelianization_groupG26, Fin.prod_univ_two,
    natCard_rootReflectionSubgroup_g26OrbitRoot 0, natCard_rootReflectionSubgroup_g26OrbitRoot 1]
  decide

/-- $G_{26}^{\mathrm{ab}} \simeq C_2 \times C_3$ is cyclic (since $\gcd(2, 3) = 1$). -/
theorem isCyclic_abelianization_groupG26 : IsCyclic (Group.Abelianization groupG26) := by
  have : ∀ j, Finite (rootReflectionSubgroup groupG26 (g26OrbitRoot j)) := fun j ↦
    Nat.finite_of_card_ne_zero (by
      rw [natCard_rootReflectionSubgroup_g26OrbitRoot]; fin_cases j <;> decide)
  rw [isCyclic_abelianization_of_hasIndependentOrbitAbelianization_iff groupG26 g26OrbitRoot
    g26OrbitRoot_ne_zero hasIndependentOrbitAbelianization_groupG26,
    funext natCard_rootReflectionSubgroup_g26OrbitRoot]; decide

end HessianGroupG26Abelianization

section WeylGroupF4Realization

/-- First simple root vector $v_{23} = (0, 1, -1, 0) \in \mathbb{C}^4$ of $G_{28} = W(F_4)$. -/
@[expose] def g28Root1 : Fin 4 → ℂ := ![0, 1, -1, 0]

/-- Definitional expansion of `g28Root1`. -/
theorem g28Root1_def : g28Root1 = ![0, 1, -1, 0] := rfl

/-- Second simple root vector $v_{34} = (0, 0, 1, -1) \in \mathbb{C}^4$ of $G_{28} = W(F_4)$. -/
@[expose] def g28Root2 : Fin 4 → ℂ := ![0, 0, 1, -1]

/-- Definitional expansion of `g28Root2`. -/
theorem g28Root2_def : g28Root2 = ![0, 0, 1, -1] := rfl

/-- Third simple root vector $e_4 = (0, 0, 0, 1) \in \mathbb{C}^4$ of $G_{28} = W(F_4)$. -/
@[expose] def g28Root3 : Fin 4 → ℂ := ![0, 0, 0, 1]

/-- Definitional expansion of `g28Root3`. -/
theorem g28Root3_def : g28Root3 = ![0, 0, 0, 1] := rfl

/-- Fourth simple root vector $h = (1, -1, -1, -1) \in \mathbb{C}^4$ of $G_{28} = W(F_4)$. -/
@[expose] def g28Root4 : Fin 4 → ℂ := ![1, -1, -1, -1]

/-- Definitional expansion of `g28Root4`. -/
theorem g28Root4_def : g28Root4 = ![1, -1, -1, -1] := rfl

@[simp] theorem g28Root1_ne_zero : g28Root1 ≠ 0 := ne_of_apply_ne (· 1) one_ne_zero

@[simp] theorem g28Root2_ne_zero : g28Root2 ≠ 0 := ne_of_apply_ne (· 2) one_ne_zero

@[simp] theorem g28Root3_ne_zero : g28Root3 ≠ 0 := ne_of_apply_ne (· 3) one_ne_zero

@[simp] theorem g28Root4_ne_zero : g28Root4 ≠ 0 := ne_of_apply_ne (· 0) one_ne_zero

@[simp] theorem inner_g28Root1 (v : Fin 4 → ℂ) : inner ℂ g28Root1 v = v 1 - v 2 := by
  simp [g28Root1, inner_fin_apply, Fin.sum_univ_four, ← sub_eq_add_neg]

@[simp] theorem inner_g28Root2 (v : Fin 4 → ℂ) : inner ℂ g28Root2 v = v 2 - v 3 := by
  simp [g28Root2, inner_fin_apply, Fin.sum_univ_four, ← sub_eq_add_neg]

@[simp] theorem inner_g28Root3 (v : Fin 4 → ℂ) : inner ℂ g28Root3 v = v 3 := by
  simp [g28Root3, inner_fin_apply, Fin.sum_univ_four]

@[simp] theorem inner_g28Root4 (v : Fin 4 → ℂ) : inner ℂ g28Root4 v = v 0 - v 1 - v 2 - v 3 := by
  simp [g28Root4, inner_fin_apply, Fin.sum_univ_four, ← sub_eq_add_neg]

/-- First simple root reflection $s_1 = r_{v_{23}, -1}$ of order $2$ for $G_{28} = W(F_4)$. -/
@[expose] noncomputable def g28Refl1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  rootReflection g28Root1 (-1)

/-- Definitional expansion of `g28Refl1`. -/
theorem g28Refl1_def : g28Refl1 = rootReflection g28Root1 (-1) := rfl

/-- Second simple root reflection $s_2 = r_{v_{34}, -1}$ of order $2$ for $G_{28} = W(F_4)$. -/
@[expose] noncomputable def g28Refl2 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  rootReflection g28Root2 (-1)

/-- Definitional expansion of `g28Refl2`. -/
theorem g28Refl2_def : g28Refl2 = rootReflection g28Root2 (-1) := rfl

/-- Third simple root reflection $s_3 = r_{e_4, -1}$ of order $2$ for $G_{28} = W(F_4)$. -/
@[expose] noncomputable def g28Refl3 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  rootReflection g28Root3 (-1)

/-- Definitional expansion of `g28Refl3`. -/
theorem g28Refl3_def : g28Refl3 = rootReflection g28Root3 (-1) := rfl

/-- Fourth simple root reflection $s_4 = r_{h, -1}$ of order $2$ for $G_{28} = W(F_4)$. -/
@[expose] noncomputable def g28Refl4 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  rootReflection g28Root4 (-1)

/-- Definitional expansion of `g28Refl4`. -/
theorem g28Refl4_def : g28Refl4 = rootReflection g28Root4 (-1) := rfl

private lemma rootReflection_g28Root1_apply (ξ : ℂˣ) (v : Fin 4 → ℂ) :
    rootReflection g28Root1 ξ v = ![v 0, v 1 - (v 1 - v 2) * 2⁻¹ * (1 - (ξ : ℂ)),
      v 2 + (v 1 - v 2) * 2⁻¹ * (1 - (ξ : ℂ)), v 3] := by
  rw [rootReflection_apply, inner_g28Root1, inner_g28Root1]
  ext i; fin_cases i <;> (dsimp [g28Root1]; ring)

private lemma rootReflection_g28Root3_apply (ξ : ℂˣ) (v : Fin 4 → ℂ) :
    rootReflection g28Root3 ξ v = ![v 0, v 1, v 2, (ξ : ℂ) * v 3] := by
  rw [rootReflection_apply, inner_g28Root3, inner_g28Root3]
  ext i; fin_cases i <;> (dsimp [g28Root3]; ring)

@[simp] theorem g28Refl1_apply (v : Fin 4 → ℂ) : g28Refl1 v = ![v 0, v 2, v 1, v 3] := by
  rw [g28Refl1_def, rootReflection_g28Root1_apply]
  ext i; fin_cases i <;> first | rfl | (dsimp; ring)

@[simp] theorem g28Refl2_apply (v : Fin 4 → ℂ) : g28Refl2 v = ![v 0, v 1, v 3, v 2] := by
  rw [g28Refl2_def, rootReflection_apply, inner_g28Root2, inner_g28Root2]
  ext i; fin_cases i <;> (dsimp [g28Root2]; ring)

@[simp] theorem g28Refl3_apply (v : Fin 4 → ℂ) : g28Refl3 v = ![v 0, v 1, v 2, -v 3] := by
  rw [g28Refl3_def, rootReflection_g28Root3_apply]; ext i; fin_cases i <;> simp

/-- Coordinate formula for the Hurwitz root reflection `g28Refl4` on $\mathbb{C}^4$. -/
theorem g28Refl4_apply (v : Fin 4 → ℂ) : g28Refl4 v =
    ![v 0 - (v 0 - v 1 - v 2 - v 3) * 2⁻¹, v 1 + (v 0 - v 1 - v 2 - v 3) * 2⁻¹,
      v 2 + (v 0 - v 1 - v 2 - v 3) * 2⁻¹, v 3 + (v 0 - v 1 - v 2 - v 3) * 2⁻¹] := by
  rw [g28Refl4_def, rootReflection_apply, inner_g28Root4, inner_g28Root4]
  ext i; fin_cases i <;> (dsimp [g28Root4]; ring)

@[simp] theorem det_g28Refl1 : LinearEquiv.det g28Refl1 = -1 :=
  det_rootReflection g28Root1_ne_zero _

@[simp] theorem det_g28Refl2 : LinearEquiv.det g28Refl2 = -1 :=
  det_rootReflection g28Root2_ne_zero _

@[simp] theorem det_g28Refl3 : LinearEquiv.det g28Refl3 = -1 :=
  det_rootReflection g28Root3_ne_zero _

@[simp] theorem det_g28Refl4 : LinearEquiv.det g28Refl4 = -1 :=
  det_rootReflection g28Root4_ne_zero _

@[simp] theorem orderOf_g28Refl1 : orderOf g28Refl1 = 2 := ord_refl_neg1 g28Root1_ne_zero

@[simp] theorem orderOf_g28Refl2 : orderOf g28Refl2 = 2 := ord_refl_neg1 g28Root2_ne_zero

@[simp] theorem orderOf_g28Refl3 : orderOf g28Refl3 = 2 := ord_refl_neg1 g28Root3_ne_zero

@[simp] theorem orderOf_g28Refl4 : orderOf g28Refl4 = 2 := ord_refl_neg1 g28Root4_ne_zero

/-- Four-element simple reflection generating set of $G_{28} = W(F_4)$. -/
noncomputable def groupG28GeneratingSet : Set ((Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) :=
  {g28Refl1, g28Refl2, g28Refl3, g28Refl4}

/-- Definitional expansion of `groupG28GeneratingSet`. -/
theorem groupG28GeneratingSet_def :
    groupG28GeneratingSet = {g28Refl1, g28Refl2, g28Refl3, g28Refl4} := by rfl

@[simp, grind =] theorem mem_groupG28GeneratingSet {g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)} :
    g ∈ groupG28GeneratingSet ↔ g = g28Refl1 ∨ g = g28Refl2 ∨ g = g28Refl3 ∨ g = g28Refl4 :=
  by rfl

/-- Concrete rank-$4$ Weyl reflection group $G_{28} = W(F_4) \le \mathrm{GL}_4(\mathbb{C})$. -/
noncomputable def groupG28 : Subgroup ((Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) :=
  Subgroup.closure groupG28GeneratingSet

/-- Definitional expansion of `groupG28`. -/
theorem groupG28_def : groupG28 = Subgroup.closure groupG28GeneratingSet := by rfl

@[simp] theorem g28Refl1_mem_groupG28 : g28Refl1 ∈ groupG28 := Subgroup.subset_closure (Or.inl rfl)

@[simp] theorem g28Refl2_mem_groupG28 : g28Refl2 ∈ groupG28 := Subgroup.subset_closure (by simp)

@[simp] theorem g28Refl3_mem_groupG28 : g28Refl3 ∈ groupG28 := Subgroup.subset_closure (by simp)

@[simp] theorem g28Refl4_mem_groupG28 : g28Refl4 ∈ groupG28 := Subgroup.subset_closure (by simp)

/-- Membership characterization for `groupG28 ≤ H` in terms of the four generating reflections. -/
@[grind =] theorem groupG28_le_iff {H : Subgroup ((Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))} :
    groupG28 ≤ H ↔ g28Refl1 ∈ H ∧ g28Refl2 ∈ H ∧ g28Refl3 ∈ H ∧ g28Refl4 ∈ H := by
  simp [groupG28_def, groupG28GeneratingSet_def, Set.insert_subset_iff]

/-- `groupG28GeneratingSet` is a reflection generating set for `groupG28`. -/
theorem isReflectionGeneratingSet_groupG28 :
    groupG28.IsReflectionGeneratingSet groupG28GeneratingSet := by
  refine ⟨fun g hg ↦ ?_, rfl⟩; rcases mem_groupG28GeneratingSet.mp hg with rfl | rfl | rfl | rfl
  exacts [isReflection_rootReflection_neg_one g28Root1_ne_zero,
    isReflection_rootReflection_neg_one g28Root2_ne_zero,
    isReflection_rootReflection_neg_one g28Root3_ne_zero,
    isReflection_rootReflection_neg_one g28Root4_ne_zero]

/-- `groupG28` is a complex reflection group on $\mathbb{C}^4$. -/
theorem isReflectionGroup_groupG28 : groupG28.IsReflectionGroup :=
  isReflectionGeneratingSet_groupG28.isReflectionGroup

/-- Every element of `groupG28` is unitary on $\mathbb{C}^4$. -/
theorem isUnitary_of_mem_groupG28 {g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)} (hg : g ∈ groupG28) :
    g.IsUnitary := by
  rw [groupG28_def] at hg; refine isUnitary_of_mem_closure (fun s hs ↦ ?_) hg
  rcases mem_groupG28GeneratingSet.mp hs with rfl | rfl | rfl | rfl
  exacts [isUnitary_rootReflection_neg_one g28Root1, isUnitary_rootReflection_neg_one g28Root2,
    isUnitary_rootReflection_neg_one g28Root3, isUnitary_rootReflection_neg_one g28Root4]

/-- `groupG28` is a proper subgroup of $\mathrm{GL}_4(\mathbb{C})$. -/
theorem groupG28_ne_top : groupG28 ≠ ⊤ :=
  ne_top_of_forall_isUnitary fun _ hg ↦ isUnitary_of_mem_groupG28 hg

/-- The pointwise fixed submodule of `groupG28` on $\mathbb{C}^4$ is $\bot$. -/
@[simp] theorem fixedSubmodule_groupG28_eq_bot : groupG28.fixedSubmodule = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  have h1 := inner_g28Root1 x ▸ orth_fixed g28Root1_ne_zero neg1_ne1 g28Refl1_mem_groupG28 hx
  have h2 := inner_g28Root2 x ▸ orth_fixed g28Root2_ne_zero neg1_ne1 g28Refl2_mem_groupG28 hx
  have h3 := inner_g28Root3 x ▸ orth_fixed g28Root3_ne_zero neg1_ne1 g28Refl3_mem_groupG28 hx
  have h4 := inner_g28Root4 x ▸ orth_fixed g28Root4_ne_zero neg1_ne1 g28Refl4_mem_groupG28 hx
  ext i; fin_cases i
  · dsimp; linear_combination h4 + h1 + 2 * h2 + 3 * h3
  · dsimp; linear_combination h1 + h2 + h3
  · dsimp; linear_combination h2 + h3
  · exact h3

/-- `groupG28` has full reflection rank $4$ on $\mathbb{C}^4$. -/
@[simp] theorem reflectionRank_groupG28 : groupG28.reflectionRank = 4 := by
  rw [Subgroup.reflectionRank_eq_sub, fixedSubmodule_groupG28_eq_bot, finrank_bot,
    Module.finrank_fin_fun]

end WeylGroupF4Realization

section WeylGroupF4Abelianization

/-- Representative roots $(v_{23}, e_4)$ for the two $12C_2$ reflection orbits of $G_{28}$. -/
@[expose] def g28OrbitRoot : Fin 2 → (Fin 4 → ℂ) := ![g28Root1, g28Root3]

@[simp] theorem g28OrbitRoot_zero : g28OrbitRoot 0 = g28Root1 := rfl

@[simp] theorem g28OrbitRoot_one : g28OrbitRoot 1 = g28Root3 := rfl

/-- Both representative orbit roots of `groupG28` are nonzero. -/
theorem g28OrbitRoot_ne_zero (j : Fin 2) : g28OrbitRoot j ≠ 0 := by
  fin_cases j <;> [exact g28Root1_ne_zero; exact g28Root3_ne_zero]

/-- Representative order-$2$ reflection generators $(s_1, s_3)$ for the two orbits of $G_{28}$. -/
noncomputable def g28OrbitGen : Fin 2 → ((Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) :=
  ![g28Refl1, g28Refl3]

@[simp] theorem g28OrbitGen_zero : g28OrbitGen 0 = g28Refl1 := by rfl

@[simp] theorem g28OrbitGen_one : g28OrbitGen 1 = g28Refl3 := by rfl

/-- Each orbit generator of `groupG28` is the involutive root reflection along `g28OrbitRoot`. -/
theorem rootReflection_g28OrbitRoot_neg_one (j : Fin 2) :
    rootReflection (g28OrbitRoot j) (-1) = g28OrbitGen j := by fin_cases j <;> rfl

/-- Long-root braid identity $(s_1 s_2) s_1 = s_2 (s_1 s_2)$ in $G_{28}$. -/
theorem g28Refl1_mul_g28Refl2_mul_g28Refl1 :
    (g28Refl1 * g28Refl2) * g28Refl1 = g28Refl2 * (g28Refl1 * g28Refl2) := by
  ext v i : 2; simp only [mul_apply_eq_comp, g28Refl1_apply, g28Refl2_apply]; fin_cases i <;> rfl

private lemma conj_g28Refl1_g28Refl2 :
    (g28Refl1 * g28Refl2) * g28Refl1 * (g28Refl1 * g28Refl2)⁻¹ = g28Refl2 :=
  mul_inv_eq_iff_eq_mul.mpr g28Refl1_mul_g28Refl2_mul_g28Refl1

/-- Short-root braid identity $(s_3 s_4) s_3 = s_4 (s_3 s_4)$ in $G_{28}$. -/
theorem g28Refl3_mul_g28Refl4_mul_g28Refl3 :
    (g28Refl3 * g28Refl4) * g28Refl3 = g28Refl4 * (g28Refl3 * g28Refl4) := by
  ext v i : 2; simp only [mul_apply_eq_comp, g28Refl3_apply, g28Refl4_apply]
  fin_cases i <;> (dsimp; ring)

private lemma conj_g28Refl3_g28Refl4 :
    (g28Refl3 * g28Refl4) * g28Refl3 * (g28Refl3 * g28Refl4)⁻¹ = g28Refl4 :=
  mul_inv_eq_iff_eq_mul.mpr g28Refl3_mul_g28Refl4_mul_g28Refl3

/-- Quartic covariant $\Phi_{28}$ on $\mathbb{C}^4$. -/
@[expose] def g28QuarticMap (v : Fin 4 → ℂ) : Fin 2 → ℂ :=
  ![2 * (v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 + v 3 ^ 4) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2,
    v 0 * v 1 * v 2 * v 3]

/-- Definitional expansion of `g28QuarticMap`. -/
theorem g28QuarticMap_def (v : Fin 4 → ℂ) : g28QuarticMap v =
    ![2 * (v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 + v 3 ^ 4) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2,
      v 0 * v 1 * v 2 * v 3] := rfl

@[simp, grind =] theorem g28QuarticMap_apply_zero (v : Fin 4 → ℂ) : g28QuarticMap v 0 =
    2 * (v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 + v 3 ^ 4) -
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 := rfl

@[simp, grind =] theorem g28QuarticMap_apply_one (v : Fin 4 → ℂ) :
    g28QuarticMap v 1 = v 0 * v 1 * v 2 * v 3 := rfl

/-- Induced linear action $\rho_{28}(g)$ on $\mathbb{C}^2$ for `g28QuarticMap`. -/
@[expose] def g28QuarticAction (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (x 0 + 8 * x 1) • g28QuarticMap (g ![1, 0, 0, 0]) + x 1 • g28QuarticMap (g ![1, 1, 1, 1])

/-- Definitional expansion of `g28QuarticAction`. -/
theorem g28QuarticAction_def (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (x : Fin 2 → ℂ) :
    g28QuarticAction g x =
      (x 0 + 8 * x 1) • g28QuarticMap (g ![1, 0, 0, 0]) + x 1 • g28QuarticMap (g ![1, 1, 1, 1]) :=
  rfl

/-- Every $g \in G_{28}$ intertwines $\Phi_{28}$ with $\rho_{28}(g)$. -/
theorem g28QuarticMap_apply_of_mem_groupG28 {g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)}
    (hg : g ∈ groupG28) (v : Fin 4 → ℂ) :
    g28QuarticMap (g v) = g28QuarticAction g (g28QuarticMap v) := by
  refine covariant_intertwine_of_mem_closure ![1, 0, 0, 0] ![1, 1, 1, 1] 8
    (by ext i; fin_cases i <;> norm_num [g28QuarticMap])
    (by ext i; fin_cases i <;> norm_num [g28QuarticMap])
    (fun h x ↦ g28QuarticAction_def h x)
    (fun s hs ↦ by rcases mem_groupG28GeneratingSet.mp hs with rfl | rfl | rfl | rfl <;> simp)
    (fun s hs w ↦ ?_) hg v
  rcases mem_groupG28GeneratingSet.mp hs with rfl | rfl | rfl | rfl <;>
    (ext i; simp only [g28QuarticAction_def, g28Refl1_apply, g28Refl2_apply, g28Refl3_apply,
      g28Refl4_apply]; fin_cases i <;> (dsimp [g28QuarticMap]; ring))

/-- Pointwise stabilizer subgroup of `g28QuarticMap` in $\mathrm{GL}_4(\mathbb{C})$. -/
def g28QuarticFixSubgroup : Subgroup ((Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) :=
  covariantFixSubgroup g28QuarticMap

/-- Definitional expansion of `g28QuarticFixSubgroup`. -/
theorem g28QuarticFixSubgroup_def : g28QuarticFixSubgroup = covariantFixSubgroup g28QuarticMap :=
  by rfl

/-- Membership characterization for `g28QuarticFixSubgroup`. -/
@[grind =] theorem mem_g28QuarticFixSubgroup_iff {g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)} :
    g ∈ g28QuarticFixSubgroup ↔ ∀ v, g28QuarticMap (g v) = g28QuarticMap v := by rfl

private lemma conj_mem_g28QuarticFixSubgroup {g k : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)}
    (hg : g ∈ groupG28) (hk : k ∈ g28QuarticFixSubgroup) : g * k * g⁻¹ ∈ g28QuarticFixSubgroup :=
  conj_mem_covariantFixSubgroup (g28QuarticMap_apply_of_mem_groupG28 hg) hk

private lemma rootReflection_g28Root1_mem_g28QuarticFixSubgroup {ξ : unitary ℂ}
    (hsG : rootReflection g28Root1 (Unitary.toUnits ξ) ∈ groupG28) :
    rootReflection g28Root1 (Unitary.toUnits ξ) ∈ g28QuarticFixSubgroup := fun v ↦ by
  rw [g28QuarticMap_apply_of_mem_groupG28 hsG v, g28QuarticAction_def,
    show rootReflection g28Root1 (Unitary.toUnits ξ) ![1, 0, 0, 0] = ![1, 0, 0, 0] by
      rw [rootReflection_g28Root1_apply]; ext i; fin_cases i <;> simp,
    show rootReflection g28Root1 (Unitary.toUnits ξ) ![1, 1, 1, 1] = ![1, 1, 1, 1] by
      rw [rootReflection_g28Root1_apply]; ext i; fin_cases i <;> simp]
  ext i; fin_cases i <;> (dsimp [g28QuarticMap]; ring)

/-- The $G_{28}$-orbit normal closure of $R_{v_{23}, G_{28}}$ lies in `g28QuarticFixSubgroup`. -/
theorem singleOrbit_groupG28_zero_le_g28QuarticFixSubgroup :
    (⨆ g : groupG28, (rootReflectionSubgroup groupG28 g28Root1).map
      (MulAut.conj g.1).toMonoidHom) ≤ g28QuarticFixSubgroup := by
  rw [iSup_le_iff]; rintro ⟨g, hg⟩ _ ⟨_, ⟨hsG, ξ, rfl⟩, rfl⟩
  exact conj_mem_g28QuarticFixSubgroup hg (rootReflection_g28Root1_mem_g28QuarticFixSubgroup hsG)

/-- The commutator $[s_3, s_4]$ does not fix $\Phi_{28}$. -/
theorem commutatorElement_g28Refl3_g28Refl4_notMem_g28QuarticFixSubgroup :
    ⁅g28Refl3, g28Refl4⁆ ∉ g28QuarticFixSubgroup := fun hmem ↦ by
  have hv := mem_g28QuarticFixSubgroup_iff.mp hmem (g28Refl4 (g28Refl3 ![1, 0, 0, 0]))
  rw [commutator_apply_mul] at hv; have h1 := congr_fun hv 1
  simp only [g28Refl3_apply, g28Refl4_apply, g28QuarticMap_apply_one] at h1; norm_num at h1

/-- The commutator subgroup $[G_{28}, G_{28}]$ is nontrivial. -/
theorem commutatorSubgroup_groupG28_ne_bot : groupG28.commutatorSubgroup ≠ ⊥ :=
  commutatorSubgroup_ne_bot_of_notMem g28Refl3_mem_groupG28 g28Refl4_mem_groupG28
    commutatorElement_g28Refl3_g28Refl4_notMem_g28QuarticFixSubgroup

/-- The commutator subgroup $[G_{28}, G_{28}]$ is a proper subgroup of $G_{28}$. -/
theorem commutatorSubgroup_groupG28_ne_self : groupG28.commutatorSubgroup ≠ groupG28 :=
  commutatorSubgroup_ne_self_of_isUnitary (fun _ hg ↦ isUnitary_of_mem_groupG28 hg)
    g28Refl1_mem_groupG28 (isReflection_rootReflection_neg_one g28Root1_ne_zero)

/-- $[G_{28}, G_{28}]$ is normal in $G_{28}$. -/
theorem commutatorSubgroup_groupG28_isNormalIn : groupG28.commutatorSubgroup.IsNormalIn groupG28 :=
  groupG28.commutatorSubgroup_isNormalIn

/-- $[G_{28}, G_{28}]$ contains no reflections. -/
theorem reflections_commutatorSubgroup_groupG28_eq_empty :
    groupG28.commutatorSubgroup.reflections = ∅ :=
  Subgroup.reflections_commutatorSubgroup_eq_empty fun _ hg ↦ isUnitary_of_mem_groupG28 hg

/-- $R_{v_{23}, G_{28}} = \langle s_1 \rangle$. -/
theorem rootReflectionSubgroup_g28Root1 :
    rootReflectionSubgroup groupG28 g28Root1 = Subgroup.zpowers g28Refl1 :=
  rootReflectionSubgroup_eq_zpowers_neg_one g28Refl1_mem_groupG28 fun ξ hsG ↦ by
    have h0100 := congr_fun (mem_g28QuarticFixSubgroup_iff.mp
      (rootReflection_g28Root1_mem_g28QuarticFixSubgroup hsG) ![0, 1, 0, 0]) 0
    rw [rootReflection_g28Root1_apply, Unitary.val_toUnits_apply] at h0100
    dsimp [g28QuarticMap] at h0100
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Unitary.val_toUnits_apply, Units.val_one]
      linear_combination h0100)

/-- $R_{e_4, G_{28}} = \langle s_3 \rangle$. -/
theorem rootReflectionSubgroup_g28Root3 :
    rootReflectionSubgroup groupG28 g28Root3 = Subgroup.zpowers g28Refl3 :=
  rootReflectionSubgroup_eq_zpowers_neg_one g28Refl3_mem_groupG28 fun ξ hsG ↦ by
    have h0011 := congr_fun (g28QuarticMap_apply_of_mem_groupG28 hsG ![0, 0, 1, 1]) 0
    have h1000 : rootReflection g28Root3 (Unitary.toUnits ξ) ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
      rw [rootReflection_g28Root3_apply]; ext i; fin_cases i <;> simp
    rw [g28QuarticAction_def, h1000, rootReflection_g28Root3_apply, rootReflection_g28Root3_apply,
      Unitary.val_toUnits_apply] at h0011; dsimp [g28QuarticMap] at h0011
    have hsq2 : ((ξ : ℂ) ^ 2 - 1) ^ 2 = 0 := by linear_combination h0011
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Unitary.val_toUnits_apply, Units.val_one]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2))

/-- $|R_{v_{23}, G_{28}}| = 2$. -/
theorem natCard_rootReflectionSubgroup_g28Root1 :
    Nat.card (rootReflectionSubgroup groupG28 g28Root1) = 2 := by
  rw [rootReflectionSubgroup_g28Root1, Nat.card_zpowers, orderOf_g28Refl1]

/-- $|R_{e_4, G_{28}}| = 2$. -/
theorem natCard_rootReflectionSubgroup_g28Root3 :
    Nat.card (rootReflectionSubgroup groupG28 g28Root3) = 2 := by
  rw [rootReflectionSubgroup_g28Root3, Nat.card_zpowers, orderOf_g28Refl3]

/-- Orbit root subgroup $R_{v_j, G_{28}} = \langle g_j \rangle$ for $j \in \mathrm{Fin}\,2$. -/
theorem rootReflectionSubgroup_g28OrbitRoot (j : Fin 2) :
    rootReflectionSubgroup groupG28 (g28OrbitRoot j) = Subgroup.zpowers (g28OrbitGen j) := by
  fin_cases j <;> [exact rootReflectionSubgroup_g28Root1; exact rootReflectionSubgroup_g28Root3]

private lemma g28OrbitGen_mem_rootReflectionSubgroup (j : Fin 2) :
    g28OrbitGen j ∈ rootReflectionSubgroup groupG28 (g28OrbitRoot j) := by
  rw [rootReflectionSubgroup_g28OrbitRoot]; exact Subgroup.mem_zpowers _

/-- `groupG28` lies in the $G_{28}$-orbit normal closure of its two orbit root subgroups. -/
theorem groupG28_le_subgroupOfOrbits :
    groupG28 ≤ subgroupOfOrbits groupG28
      fun j ↦ rootReflectionSubgroup groupG28 (g28OrbitRoot j) :=
  groupG28_le_iff.mpr ⟨le_subgroupOfOrbits _ _ 0 (g28OrbitGen_mem_rootReflectionSubgroup 0),
    conj_mem_orbits groupG28 _ 0 g28Refl1_mem_groupG28 g28Refl2_mem_groupG28
      (g28OrbitGen_mem_rootReflectionSubgroup 0) conj_g28Refl1_g28Refl2,
    le_subgroupOfOrbits _ _ 1 (g28OrbitGen_mem_rootReflectionSubgroup 1),
    conj_mem_orbits groupG28 _ 1 g28Refl3_mem_groupG28 g28Refl4_mem_groupG28
      (g28OrbitGen_mem_rootReflectionSubgroup 1) conj_g28Refl3_g28Refl4⟩

/-- $2 \times 2$ determinant functional $D_{28}(g)$ associated to `g28QuarticAction g`. -/
@[expose] def g28QuarticDet (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) : ℂ :=
  g28QuarticMap (g ![1, 0, 0, 0]) 0 * g28QuarticMap (g ![1, 1, 1, 1]) 1 -
    g28QuarticMap (g ![1, 0, 0, 0]) 1 * g28QuarticMap (g ![1, 1, 1, 1]) 0

/-- Definitional expansion of `g28QuarticDet`. -/
theorem g28QuarticDet_def (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) : g28QuarticDet g =
    g28QuarticMap (g ![1, 0, 0, 0]) 0 * g28QuarticMap (g ![1, 1, 1, 1]) 1 -
      g28QuarticMap (g ![1, 0, 0, 0]) 1 * g28QuarticMap (g ![1, 1, 1, 1]) 0 := rfl

@[simp] theorem g28QuarticDet_one : g28QuarticDet 1 = 1 := by rw [g28QuarticDet_def]; norm_num

/-- Multiplicativity $D_{28}(g h) = D_{28}(g) D_{28}(h)$ for $g \in G_{28}$ and arbitrary $h$. -/
theorem g28QuarticDet_mul {g h : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)} (hg : g ∈ groupG28) :
    g28QuarticDet (g * h) = g28QuarticDet g * g28QuarticDet h := by
  rw [g28QuarticDet_def (g * h), g28QuarticDet_def g, g28QuarticDet_def h,
    mul_apply_eq_comp g h ![1, 0, 0, 0], mul_apply_eq_comp g h ![1, 1, 1, 1],
    g28QuarticMap_apply_of_mem_groupG28 hg (h ![1, 0, 0, 0]),
    g28QuarticMap_apply_of_mem_groupG28 hg (h ![1, 1, 1, 1])]
  simp only [g28QuarticAction_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Group homomorphism $D_{28}^\times : G_{28} \to \mathbb{C}^\times$ induced by `g28QuarticDet`. -/
noncomputable def g28QuarticDetHom : groupG28 →* ℂˣ where
  toFun g := ⟨g28QuarticDet g.1, g28QuarticDet g⁻¹.1,
    by rw [← g28QuarticDet_mul g.2, Subgroup.coe_inv, mul_inv_cancel, g28QuarticDet_one],
    by rw [← g28QuarticDet_mul g⁻¹.2, Subgroup.coe_inv, inv_mul_cancel, g28QuarticDet_one]⟩
  map_one' := Units.ext g28QuarticDet_one
  map_mul' g _ := Units.ext (g28QuarticDet_mul g.2)

@[simp, grind =] theorem coe_g28QuarticDetHom_apply (g : groupG28) :
    (g28QuarticDetHom g : ℂ) = g28QuarticDet g.1 := by rfl

/-- Every $g \in G_{28}$ satisfies $D_{28}(g)^2 = 1$. -/
theorem g28QuarticDet_sq_eq_one {g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)} (hg : g ∈ groupG28) :
    g28QuarticDet g ^ 2 = 1 := by
  have hu : (g28QuarticDetHom ⟨g, hg⟩) ^ 2 = 1 :=
    pow_map_eq_one_of_forall_mem_closure groupG28_def g28QuarticDetHom 2 (fun s hs ↦ by
      have hord := pow_orderOf_eq_one s
      have hsq : s ^ 2 = 1 := by
        rcases mem_groupG28GeneratingSet.mp hs with rfl | rfl | rfl | rfl <;> simpa using hord
      rw [← map_pow, show (⟨s, groupG28_def ▸ Subgroup.subset_closure hs⟩ : groupG28) ^ 2 = 1 from
        Subtype.ext hsq, map_one]) ⟨g, hg⟩
  rw [← coe_g28QuarticDetHom_apply ⟨g, hg⟩, ← Units.val_pow_eq_pow_val, hu, Units.val_one]

/-- Orbit characters $\chi_0^{(28)} = \det \cdot D_{28}^\times$, $\chi_1^{(28)} = D_{28}^\times$. -/
noncomputable def g28ScalarChar (j : Fin 2) : groupG28 →* ℂˣ :=
  if j = 0 then groupG28.detHom * g28QuarticDetHom else g28QuarticDetHom

/-- Definitional expansion of `g28ScalarChar`. -/
theorem g28ScalarChar_def (j : Fin 2) : g28ScalarChar j =
    if j = 0 then groupG28.detHom * g28QuarticDetHom else g28QuarticDetHom := by rfl

@[simp, grind =] theorem g28ScalarChar_apply (j : Fin 2) (g : groupG28) :
    g28ScalarChar j g = if j = 0 then
      LinearEquiv.det (g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) * g28QuarticDetHom g
    else g28QuarticDetHom g := by rw [g28ScalarChar_def]; split_ifs <;> rfl

/-- `g28ScalarChar` separates the two representative orbit generators of `groupG28`. -/
theorem g28ScalarChar_g28OrbitGen (i j : Fin 2) (hi : g28OrbitGen i ∈ groupG28) :
    g28ScalarChar j ⟨g28OrbitGen i, hi⟩ = if i = j then -1 else 1 := by
  fin_cases i <;> fin_cases j <;> apply Units.ext <;> norm_num [g28QuarticDet_def]

/-- `g28ScalarChar j` sends every $g \in G_{28}$ into $R_{v_j, G_{28}}$. -/
theorem rootReflection_g28ScalarChar_mem (j : Fin 2) (g : groupG28) :
    rootReflection (g28OrbitRoot j) (g28ScalarChar j g) ∈
      rootReflectionSubgroup groupG28 (g28OrbitRoot j) := by
  have hD : (g28QuarticDetHom g) ^ 2 = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, coe_g28QuarticDetHom_apply, Units.val_one]
    exact g28QuarticDet_sq_eq_one g.2
  have hdet : LinearEquiv.det g.1 ^ 2 = 1 :=
    pow_map_eq_one_of_forall_mem_closure groupG28_def groupG28.detHom 2 (fun s hs ↦ by
      rw [Subgroup.detHom_apply]
      rcases mem_groupG28GeneratingSet.mp hs with rfl | rfl | rfl | rfl <;> simp) g
  refine rootReflection_mem_of_sq_eq_one ?_ ?_
  · rw [rootReflection_g28OrbitRoot_neg_one]; exact g28OrbitGen_mem_rootReflectionSubgroup j
  · rw [g28ScalarChar_apply]; split_ifs <;> [rw [mul_pow, hdet, hD, one_mul]; exact hD]

/-- Orbit-separating homomorphism $\hat{\chi}_j : G_{28} \to R_{v^{\mathrm{orb}}_j, G_{28}}$. -/
noncomputable def g28OrbitHom (j : Fin 2) :
    groupG28 →* rootReflectionSubgroup groupG28 (g28OrbitRoot j) :=
  orbitHomOfScalarChar (g28OrbitRoot j) (g28ScalarChar j) (rootReflection_g28ScalarChar_mem j)

/-- Definitional expansion of `g28OrbitHom`. -/
theorem g28OrbitHom_def (j : Fin 2) : g28OrbitHom j =
    orbitHomOfScalarChar (g28OrbitRoot j) (g28ScalarChar j) (rootReflection_g28ScalarChar_mem j) :=
  by rfl

@[simp, grind =] theorem coe_g28OrbitHom_apply (j : Fin 2) (g : groupG28) :
    (g28OrbitHom j g : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) =
      rootReflection (g28OrbitRoot j) (g28ScalarChar j g) := by rfl

/-- $(G_{28}, v^{\mathrm{orb}}_{28})$ has independent orbit abelianization. -/
theorem hasIndependentOrbitAbelianization_groupG28 :
    HasIndependentOrbitAbelianization groupG28 g28OrbitRoot :=
  hasIndependentOrbitAbelianization_of_zpowers_scalarChar groupG28 g28OrbitRoot g28OrbitGen
    (fun _ ↦ -1) rootReflection_g28OrbitRoot_neg_one rootReflectionSubgroup_g28OrbitRoot
    groupG28_le_subgroupOfOrbits g28ScalarChar rootReflection_g28ScalarChar_mem
    g28ScalarChar_g28OrbitGen

/-- Canonical isomorphism $\prod_j R_{v^{\mathrm{orb}}_j, G_{28}} \simeq^* G_{28}^{\mathrm{ab}}$. -/
noncomputable def g28AbelianizationMulEquiv :
    (∀ j : Fin 2,
      rootReflectionSubgroup groupG28 (g28OrbitRoot j)) ≃* Group.Abelianization groupG28 :=
  orbitProductMulEquivAbelianization groupG28 g28OrbitRoot
    hasIndependentOrbitAbelianization_groupG28

/-- Definitional expansion of `g28AbelianizationMulEquiv`. -/
theorem g28AbelianizationMulEquiv_def : g28AbelianizationMulEquiv =
    orbitProductMulEquivAbelianization groupG28 g28OrbitRoot
      hasIndependentOrbitAbelianization_groupG28 := by rfl

@[simp, grind =] theorem g28AbelianizationMulEquiv_apply
    (s : ∀ j : Fin 2, rootReflectionSubgroup groupG28 (g28OrbitRoot j)) :
    g28AbelianizationMulEquiv s = orbitProductToAbelianization groupG28 g28OrbitRoot s := by rfl

@[simp] theorem g28AbelianizationMulEquiv_symm_rootReflectionToAbelianization
    (j : Fin 2) (s : rootReflectionSubgroup groupG28 (g28OrbitRoot j)) :
    g28AbelianizationMulEquiv.symm (rootReflectionToAbelianization groupG28 (g28OrbitRoot j) s) =
      Pi.mulSingle j s :=
  orbitProductMulEquivAbelianization_symm_rootReflectionToAbelianization groupG28 g28OrbitRoot
    hasIndependentOrbitAbelianization_groupG28 j s

/-- $|R_{v^{\mathrm{orb}}_{28, j}, G_{28}}| = 2$ for both $j \in \mathrm{Fin}\,2$. -/
theorem natCard_rootReflectionSubgroup_g28OrbitRoot (j : Fin 2) :
    Nat.card (rootReflectionSubgroup groupG28 (g28OrbitRoot j)) = 2 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  exacts [natCard_rootReflectionSubgroup_g28Root1, natCard_rootReflectionSubgroup_g28Root3]

/-- $|G_{28}^{\mathrm{ab}}| = 4$. -/
theorem natCard_abelianization_groupG28 : Nat.card (Group.Abelianization groupG28) = 4 := by
  rw [natCard_abelianization_eq_prod groupG28 g28OrbitRoot
    hasIndependentOrbitAbelianization_groupG28, Fin.prod_univ_two,
    natCard_rootReflectionSubgroup_g28OrbitRoot 0, natCard_rootReflectionSubgroup_g28OrbitRoot 1]
  decide

/-- $G_{28}^{\mathrm{ab}} \simeq C_2 \times C_2$ is non-cyclic. -/
theorem not_isCyclic_abelianization_groupG28 : ¬ IsCyclic (Group.Abelianization groupG28) := by
  have : ∀ j, Finite (rootReflectionSubgroup groupG28 (g28OrbitRoot j)) := fun j ↦
    Nat.finite_of_card_ne_zero (by rw [natCard_rootReflectionSubgroup_g28OrbitRoot]; decide)
  rw [isCyclic_abelianization_of_hasIndependentOrbitAbelianization_iff groupG28 g28OrbitRoot
    g28OrbitRoot_ne_zero hasIndependentOrbitAbelianization_groupG28,
    funext natCard_rootReflectionSubgroup_g28OrbitRoot]; decide

end WeylGroupF4Abelianization

end PaperLib.ComplexReflectionGroup
end
