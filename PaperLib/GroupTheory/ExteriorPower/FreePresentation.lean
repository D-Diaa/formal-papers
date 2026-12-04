module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.ExteriorPower.NonabelianSquare
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient

import Mathlib.GroupTheory.SemidirectProduct

/-!
# Free Presentations, Injectivity on Free Groups, and the Exterior Center

This module proves the **Miller–Brown–Loday free group theorem** (`commutatorHom` is injective on
free groups, identifying `NonabelianExteriorSquare (FreeGroup α)` with `commutator (FreeGroup α)`),
establishes the **free presentation quotient isomorphism**
$G \wedge G \simeq_* [F / [F, R], F / [F, R]]$ and the **Hopf–Schur kernel identification**
$\ker(\kappa_G) \simeq_* \mathrm{Multiplicative}(M(G))$ for an arbitrary group $G$, and develops
the **exterior center** $Z^\wedge(G)$ (`Group.exteriorCenter`), proving its coincidence with the
Beyl–Tappe epicenter $Z^*(G)$ (`Group.epicenter`) and its capability characterization:

1. **Five-term / Peiffer commutator identities**
   (`NonabelianExteriorSquare.wedge_commutatorElement_right`,
   `NonabelianExteriorSquare.wedge_commutatorHom_right`): in $G \wedge G$,
   $a \wedge \kappa_G(t) = (a \cdot t)\, t^{-1}$ and $\kappa_G(t) \wedge a = t\, (a \cdot t)^{-1}$.
2. **Miller–Brown–Loday Free Group Theorem**
   (`NonabelianExteriorSquare.injective_commutatorHom_freeGroup`,
   `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv`): reduction to finitely generated free
   groups via finite support, inductive tower of semidirect products
   $E_{k+1} = E_k \rtimes \mathbb{Z}$, and the splitting $\sigma : F_n \to_* E_n$ yielding
   injectivity of
   $\kappa_{F_\alpha} : F_\alpha \wedge F_\alpha \xrightarrow{\sim} [F_\alpha, F_\alpha]$.
3. **Free Presentation Quotient and Schur Multiplier Identification**
   (`NonabelianExteriorSquare.commutatorQuotMulEquiv`,
   `NonabelianExteriorSquare.coe_commutatorQuotMulEquiv_comp_proj`,
   `NonabelianExteriorSquare.kerCommutatorHomMulEquiv`): for every free presentation
   $\pi : \mathrm{FreeGroup}(\alpha) \twoheadrightarrow G$ with $R = \ker(\pi)$,
   $G \wedge G \simeq_* [F/[F, R], F/[F, R]]$ intertwines $\kappa_G$ with the canonical central
   extension $F/[F, R] \to_* G$, identifying $\ker(\kappa_G)$ with $\mathrm{Multiplicative}(M(G))$.
4. **Exterior Center and Capability** (`Group.exteriorCenter`, `Group.exteriorCenter_le_center`,
   `Group.exteriorCenter_congr`, `Group.exteriorCenter_eq_epicenter`,
   `Group.isCapable_iff_exteriorCenter_eq_bot`, `Group.exteriorCenter_le_of_isCapable_quotient`,
   `Group.exteriorCenter_eq_top_of_isCyclic`): characterization of capability via $Z^\wedge(G) = 1$,
   vanishing on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ and $D_8 = \mathrm{DihedralGroup}\, 4$,
   equality with $\top$ on $\mathbb{Z}/4\mathbb{Z}$, and nontrivial proper witness on
   $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `NonabelianExteriorSquare.wedge_commutatorElement_right`,
  `NonabelianExteriorSquare.wedge_commutatorElement_left`,
  `NonabelianExteriorSquare.wedge_commutatorHom_right`,
  `NonabelianExteriorSquare.wedge_commutatorHom_left`
- `NonabelianExteriorSquare.injective_commutatorHom_freeGroup`,
  `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv`,
  `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv_wedge`,
  `NonabelianExteriorSquare.coe_freeGroupCommutatorMulEquiv_wedge`,
  `NonabelianExteriorSquare.coe_freeGroupCommutatorMulEquiv`,
  `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv_symm_commutatorElement`
- `NonabelianExteriorSquare.commutatorQuotMulEquiv`,
  `NonabelianExteriorSquare.commutatorQuotMulEquiv_wedge`,
  `NonabelianExteriorSquare.coe_commutatorQuotMulEquiv_wedge`,
  `NonabelianExteriorSquare.commutatorQuotMulEquiv_symm_commutatorElement`,
  `NonabelianExteriorSquare.coe_commutatorQuotMulEquiv_comp_proj`,
  `NonabelianExteriorSquare.kerCommutatorHomMulEquiv`,
  `NonabelianExteriorSquare.hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquiv_iff`,
  `NonabelianExteriorSquare.kerCommutatorHomMulEquiv_symm_hopfFreeAddEquiv_symm`
- `Group.exteriorCenter`, `Group.exteriorCenter_def`, `Group.mem_exteriorCenter_iff`,
  `Group.exteriorCenter_le_center`, `Group.instNormalExteriorCenter`,
  `Group.mem_exteriorCenter_map_iff`, `Group.exteriorCenter_congr`,
  `Group.exteriorCenter_eq_epicenter`, `Group.isCapable_iff_exteriorCenter_eq_bot`,
  `Group.exteriorCenter_le_of_isCapable_quotient`, `Group.exteriorCenter_eq_top_of_isCyclic`
- `Group.exteriorCenter_perm_fin_three`, `Group.exteriorCenter_dihedralGroup_four`,
  `Group.exteriorCenter_multiplicative_zmod_four`,
  `Group.exteriorCenter_zmod_four_prod_zmod_two_witness`

## Source correspondence

- C. Miller (1952), "The second homology group of a group; relations among commutators",
  Proc. Amer. Math. Soc. 3, 588–595 (free-group commutator injectivity and free-presentation
  identification of $G \wedge G$ and $\ker(\kappa_G) \simeq M(G)$).
- R. Brown and J.-L. Loday (1987), "Van Kampen theorems for diagrams of spaces",
  Topology 26, 311–335 (crossed-module structure on $\kappa_G$ and universal exterior square).
- F. R. Beyl and J. Tappe (1982), *Group Extensions, Representations, and the Schur Multiplicator*;
  G. Ellis (1995), "Tensor products and $q$-crossed modules", J. London Math. Soc. 51, 243–258
  (coincidence of the exterior center $Z^\wedge(G)$ with the epicenter $Z^*(G)$).
-/

public section

open Subgroup
open scoped commutatorElement

universe u v

/-! ## 1. Five-Term / Peiffer Commutator Identities in `NonabelianExteriorSquare` -/

namespace NonabelianExteriorSquare

open PaperLib PaperLib.NonabelianExteriorSquare

section PeifferCommutator

variable {G : Type*} [Group G]

private lemma mkHom_surjective : Function.Surjective (mkHom (G := G)) := by
  rw [mkHom_def]
  exact QuotientGroup.mk'_surjective _

/-- In $G \wedge G$, the exterior product with a commutator satisfies
$a \wedge [b, c] = (a \cdot (b \wedge c))\, (b \wedge c)^{-1}$. -/
theorem wedge_commutatorElement_right (a b c : G) :
    wedge a ⁅b, c⁆ = (a • wedge b c) * (wedge b c)⁻¹ := by
  have h1 : wedge (a * b) c = (a • wedge b c) * wedge a c := by
    rw [wedge_mul_left, smul_wedge]
  have h2 : wedge (a * b) c = wedge a (b * c * b⁻¹) * wedge b c := by
    have hab : a * b = b * (b⁻¹ * a * b) := by group
    have hconj : b * (b⁻¹ * a * b) * b⁻¹ = a := by group
    calc
      wedge (a * b) c = wedge (b * (b⁻¹ * a * b)) c := by rw [hab]
      _ = wedge (b * (b⁻¹ * a * b) * b⁻¹) (b * c * b⁻¹) * wedge b c := wedge_mul_left _ _ _
      _ = wedge a (b * c * b⁻¹) * wedge b c := by rw [hconj]
  have h3 : wedge a (b * c * b⁻¹) =
      wedge a ⁅b, c⁆ * ((wedge b c) * (wedge a c) * (wedge b c)⁻¹) := by
    have hbc : b * c * b⁻¹ = ⁅b, c⁆ * c := by
      rw [commutatorElement_def]
      group
    rw [hbc, wedge_mul_right, ← smul_wedge, ← commutatorHom_wedge b c,
      IsCrossedModule.peiffer (bdy := commutatorHom)]
  have h4 : (a • wedge b c) * wedge a c = (wedge a ⁅b, c⁆ * wedge b c) * wedge a c := by
    calc
      (a • wedge b c) * wedge a c = wedge (a * b) c := h1.symm
      _ = wedge a (b * c * b⁻¹) * wedge b c := h2
      _ = (wedge a ⁅b, c⁆ * ((wedge b c) * (wedge a c) * (wedge b c)⁻¹)) * wedge b c := by rw [h3]
      _ = (wedge a ⁅b, c⁆ * wedge b c) * wedge a c := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
  exact eq_mul_inv_of_mul_eq (mul_right_cancel h4).symm

/-- Symmetric Peiffer commutator identity on the left:
$[b, c] \wedge a = (b \wedge c)\, (a \cdot (b \wedge c))^{-1}$. -/
theorem wedge_commutatorElement_left (a b c : G) :
    wedge ⁅b, c⁆ a = wedge b c * (a • wedge b c)⁻¹ := by
  rw [← inv_wedge, wedge_commutatorElement_right, mul_inv_rev, inv_inv]

/-- Five-term Peiffer identity for an arbitrary element $t \in G \wedge G$:
$a \wedge \kappa_G(t) = (a \cdot t)\, t^{-1}$. -/
theorem wedge_commutatorHom_right (a : G) (t : NonabelianExteriorSquare G) :
    wedge a (commutatorHom t) = (a • t) * t⁻¹ := by
  obtain ⟨w, rfl⟩ := mkHom_surjective t
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rw [map_one, map_one, wedge_one_right, smul_one, inv_one, mul_one]
  · rintro ⟨b, c⟩
    rw [mkHom_of, commutatorHom_wedge, wedge_commutatorElement_right]
  · rintro ⟨b, c⟩ _
    rw [map_inv, mkHom_of, map_inv, commutatorHom_wedge, commutatorElement_inv b c,
      wedge_commutatorElement_right, ← inv_wedge b c, inv_inv]
  · intro w₁ w₂ ih₁ ih₂
    rw [map_mul, map_mul, smul_mul', mul_inv_rev]
    set u₁ := mkHom w₁
    set u₂ := mkHom w₂
    have hpeiff : commutatorHom u₁ • ((a • u₂) * u₂⁻¹) = u₁ * ((a • u₂) * u₂⁻¹) * u₁⁻¹ :=
      IsCrossedModule.peiffer (bdy := commutatorHom) u₁ ((a • u₂) * u₂⁻¹)
    rw [wedge_mul_right, ← smul_wedge, ih₁, ih₂, hpeiff]
    group

/-- Symmetric five-term Peiffer identity on the left:
$\kappa_G(t) \wedge a = t\, (a \cdot t)^{-1}$. -/
theorem wedge_commutatorHom_left (t : NonabelianExteriorSquare G) (a : G) :
    wedge (commutatorHom t) a = t * (a • t)⁻¹ := by
  rw [← inv_wedge, wedge_commutatorHom_right, mul_inv_rev, inv_inv]

end PeifferCommutator

/-! ## 2. Miller–Brown–Loday Free Group Theorem -/

section FreeGroupInjectivity

private lemma exists_fin_support_freeGroup {α : Type*} (x : FreeGroup α) :
    ∃ (S : Finset α) (x₀ : FreeGroup S), FreeGroup.map (↑) x₀ = x := by
  classical
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, map_one _⟩
  · intro a
    exact ⟨{a}, FreeGroup.of ⟨a, Finset.mem_singleton_self a⟩, rfl⟩
  · intro a _
    exact ⟨{a}, (FreeGroup.of ⟨a, Finset.mem_singleton_self a⟩)⁻¹, rfl⟩
  · rintro y z ⟨S₁, y₀, hy⟩ ⟨S₂, z₀, hz⟩
    refine ⟨S₁ ∪ S₂,
      FreeGroup.map (Set.inclusion Finset.subset_union_left) y₀ *
        FreeGroup.map (Set.inclusion Finset.subset_union_right) z₀, ?_⟩
    rw [map_mul, FreeGroup.map.comp, FreeGroup.map.comp]
    change FreeGroup.map (↑) y₀ * FreeGroup.map (↑) z₀ = y * z
    rw [hy, hz]

private lemma exists_fin_support_word {α : Type*}
    (w : FreeGroup (FreeGroup α × FreeGroup α)) :
    ∃ (S : Finset α) (w₀ : FreeGroup (FreeGroup S × FreeGroup S)),
      FreeGroup.map (Prod.map (FreeGroup.map (↑)) (FreeGroup.map (↑))) w₀ = w := by
  classical
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, map_one _⟩
  · rintro ⟨u, v⟩
    obtain ⟨S₁, u₀, hu⟩ := exists_fin_support_freeGroup u
    obtain ⟨S₂, v₀, hv⟩ := exists_fin_support_freeGroup v
    let ι₁ : FreeGroup S₁ →* FreeGroup (↥(S₁ ∪ S₂)) :=
      FreeGroup.map (Set.inclusion Finset.subset_union_left)
    let ι₂ : FreeGroup S₂ →* FreeGroup (↥(S₁ ∪ S₂)) :=
      FreeGroup.map (Set.inclusion Finset.subset_union_right)
    refine ⟨S₁ ∪ S₂, FreeGroup.of (ι₁ u₀, ι₂ v₀), ?_⟩
    rw [FreeGroup.map.of, Prod.map_apply]
    have hu' : FreeGroup.map (↑) (ι₁ u₀) = u := by
      dsimp only [ι₁]
      rw [FreeGroup.map.comp]
      exact hu
    have hv' : FreeGroup.map (↑) (ι₂ v₀) = v := by
      dsimp only [ι₂]
      rw [FreeGroup.map.comp]
      exact hv
    rw [hu', hv']
  · rintro ⟨u, v⟩ ⟨S, w₀, hw⟩
    exact ⟨S, w₀⁻¹, by rw [map_inv, hw]⟩
  · rintro w₁ w₂ ⟨S₁, w₁₀, hw₁⟩ ⟨S₂, w₂₀, hw₂⟩
    let j₁ : FreeGroup S₁ × FreeGroup S₁ → FreeGroup (↥(S₁ ∪ S₂)) × FreeGroup (↥(S₁ ∪ S₂)) :=
      Prod.map (FreeGroup.map (Set.inclusion Finset.subset_union_left))
        (FreeGroup.map (Set.inclusion Finset.subset_union_left))
    let j₂ : FreeGroup S₂ × FreeGroup S₂ → FreeGroup (↥(S₁ ∪ S₂)) × FreeGroup (↥(S₁ ∪ S₂)) :=
      Prod.map (FreeGroup.map (Set.inclusion Finset.subset_union_right))
        (FreeGroup.map (Set.inclusion Finset.subset_union_right))
    refine ⟨S₁ ∪ S₂, FreeGroup.map j₁ w₁₀ * FreeGroup.map j₂ w₂₀, ?_⟩
    rw [map_mul, FreeGroup.map.comp, FreeGroup.map.comp]
    have hcomp₁ :
        Prod.map (FreeGroup.map ((↑) : ↥(S₁ ∪ S₂) → α))
            (FreeGroup.map ((↑) : ↥(S₁ ∪ S₂) → α)) ∘ j₁ =
          Prod.map (FreeGroup.map ((↑) : ↥S₁ → α)) (FreeGroup.map ((↑) : ↥S₁ → α)) := by
      funext p
      obtain ⟨a, b⟩ := p
      simp [j₁, FreeGroup.map.comp, Function.comp_def]
    have hcomp₂ :
        Prod.map (FreeGroup.map ((↑) : ↥(S₁ ∪ S₂) → α))
            (FreeGroup.map ((↑) : ↥(S₁ ∪ S₂) → α)) ∘ j₂ =
          Prod.map (FreeGroup.map ((↑) : ↥S₂ → α)) (FreeGroup.map ((↑) : ↥S₂ → α)) := by
      funext p
      obtain ⟨a, b⟩ := p
      simp [j₂, FreeGroup.map.comp, Function.comp_def]
    rw [hcomp₁, hcomp₂, hw₁, hw₂]

private lemma map_mkHom {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (w : FreeGroup (G × G)) :
    map φ (mkHom w) = mkHom (FreeGroup.map (Prod.map φ φ) w) := by
  have hhom : (map φ).comp mkHom = mkHom.comp (FreeGroup.map (Prod.map φ φ)) := by
    refine FreeGroup.ext_hom _ _ fun p ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, mkHom_of, map_wedge, FreeGroup.map.of,
      Prod.map_apply, mkHom_of]
  exact DFunLike.congr_fun hhom w

private lemma multInt_hom_ext {M : Type*} [Group M] {f g : Multiplicative ℤ →* M}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun z ↦ ?_
  have hz : z = Multiplicative.ofAdd (1 : ℤ) ^ z.toAdd := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [hz, map_zpow, map_zpow, h]

private lemma mulAut_zpow_comp_eq {A B : Type*} [Group A] [Group B]
    (ι : A →* B) (β : MulAut B) (α : MulAut A)
    (h : ∀ x, β (ι x) = ι (α x)) (z : ℤ) (x : A) :
    (β ^ z) (ι x) = ι ((α ^ z) x) := by
  have hnat : ∀ (n : ℕ) (x : A), (β ^ n) (ι x) = ι ((α ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih, h]
  have hinv : ∀ x : A, β⁻¹ (ι x) = ι (α⁻¹ x) := fun x ↦ by
    apply β.injective
    rw [MulAut.apply_inv_self, h, MulAut.apply_inv_self]
  have hinvNat : ∀ (n : ℕ) (x : A), ((β⁻¹) ^ n) (ι x) = ι (((α⁻¹) ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih, hinv]
  cases z with
  | ofNat n => simpa using hnat n x
  | negSucc n => simpa [zpow_negSucc, inv_pow] using hinvNat (n + 1) x

private def zpowAutHom {E : Type} [Group E] (α : MulAut E) :
    Multiplicative ℤ →* MulAut E where
  toFun z := α ^ z.toAdd
  map_one' := by simp
  map_mul' z₁ z₂ := by simp [zpow_add]

private lemma semidirect_extension_step {n : ℕ}
    (E : Type) [Group E]
    (j : NonabelianExteriorSquare (FreeGroup (Fin n)) →* E)
    (hj : Function.Injective j)
    (Φ : FreeGroup (Fin n) →* MulAut E)
    (hpeiffer : ∀ u e, j u * e * (j u)⁻¹ = Φ (commutatorHom u) e)
    (hequiv : ∀ g u, Φ g (j u) = j (g • u))
    (k : ℕ) (hk : k + 1 ≤ n)
    (x : Fin k → E)
    (hx_conj : ∀ (i : Fin k) (e : E),
      x i * e * (x i)⁻¹ = Φ (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) e)
    (hx_act : ∀ (i : Fin k) (g : FreeGroup (Fin n)),
      Φ g (x i) =
        j (wedge g (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)) * x i) :
    ∃ (E' : Type) (_ : Group E')
      (j' : NonabelianExteriorSquare (FreeGroup (Fin n)) →* E'),
      Function.Injective j' ∧
      ∃ (Φ' : FreeGroup (Fin n) →* MulAut E'),
        (∀ u e', j' u * e' * (j' u)⁻¹ = Φ' (commutatorHom u) e') ∧
        (∀ g u, Φ' g (j' u) = j' (g • u)) ∧
        ∃ (x' : Fin (k + 1) → E'),
          (∀ (i : Fin (k + 1)) (e' : E'),
            x' i * e' * (x' i)⁻¹ =
              Φ' (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) e') ∧
          (∀ (i : Fin (k + 1)) (g : FreeGroup (Fin n)),
            Φ' g (x' i) =
              j' (wedge g (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) * x' i) := by
  let a : FreeGroup (Fin n) := FreeGroup.of ⟨k, hk⟩
  let φ : Multiplicative ℤ →* MulAut E := zpowAutHom (Φ a)
  let E' := E ⋊[φ] Multiplicative ℤ
  let j' : NonabelianExteriorSquare (FreeGroup (Fin n)) →* E' :=
    SemidirectProduct.inl.comp j
  have hj' : Function.Injective j' := SemidirectProduct.inl_injective.comp hj
  let y : FreeGroup (Fin n) → E' := fun g ↦
    SemidirectProduct.inl (j (wedge g a)) * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  let fn : FreeGroup (Fin n) → E →* E' := fun g ↦
    SemidirectProduct.inl.comp (Φ g).toMonoidHom
  let fg : FreeGroup (Fin n) → Multiplicative ℤ →* E' := fun g ↦
    { toFun := fun z ↦ y g ^ z.toAdd
      map_one' := by simp
      map_mul' := fun z₁ z₂ ↦ by simp [zpow_add] }
  have hcompat (g : FreeGroup (Fin n)) (z : Multiplicative ℤ) :
      (fn g).comp (φ z).toMonoidHom = (MulAut.conj (fg g z)).toMonoidHom.comp (fn g) := by
    have h1 : ∀ e₀ : E,
        MulAut.conj (y g) (SemidirectProduct.inl e₀) =
          SemidirectProduct.inl ((Φ g * Φ a * (Φ g)⁻¹) e₀) := fun e₀ ↦ by
      have hinr :
          (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ℤ)) *
              SemidirectProduct.inl e₀ *
              (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ : E') =
            SemidirectProduct.inl (Φ a e₀) := by
        rw [← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut]
        change SemidirectProduct.inl ((Φ a ^ (1 : ℤ)) e₀) = _
        rw [zpow_one]
      calc
        MulAut.conj (y g) (SemidirectProduct.inl e₀)
            = SemidirectProduct.inl (j (wedge g a)) *
                (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
                  SemidirectProduct.inl e₀ *
                  (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹) *
                (SemidirectProduct.inl (j (wedge g a)))⁻¹ := by
              simp only [y, MulAut.conj_apply, mul_inv_rev, mul_assoc]
        _ = SemidirectProduct.inl (j (wedge g a) * Φ a e₀ * (j (wedge g a))⁻¹) := by
              rw [hinr, ← map_inv, ← map_mul, ← map_mul]
        _ = SemidirectProduct.inl (Φ (commutatorHom (wedge g a)) (Φ a e₀)) := by
              rw [hpeiffer]
        _ = SemidirectProduct.inl (Φ (g * a * g⁻¹) e₀) := by
              rw [commutatorHom_wedge, ← MulAut.mul_apply, ← map_mul]
              congr 2
              rw [commutatorElement_def]
              group
        _ = SemidirectProduct.inl ((Φ g * Φ a * (Φ g)⁻¹) e₀) := by
              simp only [map_mul, map_inv]
    refine MonoidHom.ext fun e ↦ ?_
    change SemidirectProduct.inl (Φ g ((Φ a ^ z.toAdd) e)) =
      fg g z * SemidirectProduct.inl (Φ g e) * (fg g z)⁻¹
    have hzpow := mulAut_zpow_comp_eq (SemidirectProduct.inl (φ := φ)) (MulAut.conj (y g))
      (Φ g * Φ a * (Φ g)⁻¹) h1 z.toAdd (Φ g e)
    have hconj_l : (MulAut.conj (y g) ^ z.toAdd) (SemidirectProduct.inl (Φ g e)) =
        fg g z * SemidirectProduct.inl (Φ g e) * (fg g z)⁻¹ := by
      rw [← map_zpow MulAut.conj (y g) z.toAdd]
      rfl
    have hconj_r : ((Φ g * Φ a * (Φ g)⁻¹) ^ z.toAdd) (Φ g e) = Φ g ((Φ a ^ z.toAdd) e) := by
      rw [conj_zpow]
      simp [MulAut.mul_apply]
    rw [hconj_l, hconj_r] at hzpow
    exact hzpow.symm
  let step : FreeGroup (Fin n) → E' →* E' := fun g ↦
    SemidirectProduct.lift (fn g) (fg g) (hcompat g)
  have hstep_inl (g : FreeGroup (Fin n)) (e : E) :
      step g (SemidirectProduct.inl e) = SemidirectProduct.inl (Φ g e) :=
    SemidirectProduct.lift_inl _ _ _ e
  have hstep_inr1 (g : FreeGroup (Fin n)) :
      step g (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) =
        SemidirectProduct.inl (j (wedge g a)) *
          SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [SemidirectProduct.lift_inr]
    change y g ^ (1 : ℤ) = y g
    exact zpow_one _
  have hstep_one : step 1 = MonoidHom.id E' := by
    refine SemidirectProduct.hom_ext ?_ (multInt_hom_ext ?_)
    · refine MonoidHom.ext fun e ↦ ?_
      simp [hstep_inl]
    · simp [hstep_inr1]
  have hstep_mul (g₁ g₂ : FreeGroup (Fin n)) :
      step (g₁ * g₂) = (step g₁).comp (step g₂) := by
    refine SemidirectProduct.hom_ext ?_ (multInt_hom_ext ?_)
    · refine MonoidHom.ext fun e ↦ ?_
      simp [hstep_inl, map_mul, MulAut.mul_apply]
    · simp only [MonoidHom.comp_apply, hstep_inr1, map_mul]
      rw [hstep_inl, hequiv, ← mul_assoc, ← map_mul, ← map_mul, smul_wedge, ← wedge_mul_left]
  let stepAut : FreeGroup (Fin n) → MulAut E' := fun g ↦
    { toFun := step g
      invFun := step g⁻¹
      left_inv := fun e' ↦ by
        rw [← MonoidHom.comp_apply, ← hstep_mul, inv_mul_cancel, hstep_one, MonoidHom.id_apply]
      right_inv := fun e' ↦ by
        rw [← MonoidHom.comp_apply, ← hstep_mul, mul_inv_cancel, hstep_one, MonoidHom.id_apply]
      map_mul' := map_mul (step g) }
  let Φ' : FreeGroup (Fin n) →* MulAut E' :=
    { toFun := stepAut
      map_one' := MulEquiv.ext fun e' ↦ DFunLike.congr_fun hstep_one e'
      map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun e' ↦ DFunLike.congr_fun (hstep_mul g₁ g₂) e' }
  have hΦ'_apply (g : FreeGroup (Fin n)) (e' : E') : Φ' g e' = step g e' := rfl
  have hequiv' (g : FreeGroup (Fin n)) (u : NonabelianExteriorSquare (FreeGroup (Fin n))) :
      Φ' g (j' u) = j' (g • u) := by
    change step g (SemidirectProduct.inl (j u)) = SemidirectProduct.inl (j (g • u))
    rw [hstep_inl, hequiv]
  have hpeiffer' (u : NonabelianExteriorSquare (FreeGroup (Fin n))) (e' : E') :
      j' u * e' * (j' u)⁻¹ = Φ' (commutatorHom u) e' := by
    have hhom : (MulAut.conj (j' u)).toMonoidHom = (Φ' (commutatorHom u)).toMonoidHom := by
      refine SemidirectProduct.hom_ext ?_ (multInt_hom_ext ?_)
      · refine MonoidHom.ext fun e ↦ ?_
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          j', hΦ'_apply, hstep_inl]
        change SemidirectProduct.inl (j u) * SemidirectProduct.inl e *
            (SemidirectProduct.inl (j u))⁻¹ =
          SemidirectProduct.inl (Φ (commutatorHom u) e)
        rw [← map_inv, ← map_mul, ← map_mul, hpeiffer]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          hΦ'_apply, hstep_inr1]
        have hinr :
            (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ℤ)) *
                (SemidirectProduct.inl (j u))⁻¹ *
                (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ : E') =
              SemidirectProduct.inl (Φ a (j u)⁻¹) := by
          rw [← map_inv SemidirectProduct.inr, ← map_inv SemidirectProduct.inl,
            ← SemidirectProduct.inl_aut]
          change SemidirectProduct.inl ((Φ a ^ (1 : ℤ)) (j u)⁻¹) = _
          rw [zpow_one]
        have hw : u * (a • u)⁻¹ = wedge (commutatorHom u) a := by
          rw [← inv_wedge, wedge_commutatorHom_right, mul_inv_rev, inv_inv]
        calc
          j' u * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) * (j' u)⁻¹
              = SemidirectProduct.inl (j u) *
                  (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
                    (SemidirectProduct.inl (j u))⁻¹ *
                    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹) *
                  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
                simp only [j', MonoidHom.comp_apply]
                group
          _ = SemidirectProduct.inl (j u * (Φ a (j u))⁻¹) *
                SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
                rw [hinr, map_inv, ← map_mul]
          _ = SemidirectProduct.inl (j (u * (a • u)⁻¹)) *
                SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
                rw [hequiv, ← map_inv, ← map_mul]
          _ = SemidirectProduct.inl (j (wedge (commutatorHom u) a)) *
                SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by rw [hw]
    exact DFunLike.congr_fun hhom e'
  let x' : Fin (k + 1) → E' :=
    Fin.lastCases (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
      (fun i ↦ SemidirectProduct.inl (x i))
  have hx_act' (i : Fin (k + 1)) (g : FreeGroup (Fin n)) :
      Φ' g (x' i) = j' (wedge g (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) * x' i := by
    induction i using Fin.lastCases with
    | last =>
      simp [x', hΦ'_apply, hstep_inr1, j', a]
    | cast i₀ =>
      simp only [x', Fin.lastCases_castSucc, hΦ'_apply, hstep_inl, Fin.val_castSucc]
      rw [hx_act i₀ g, map_mul]
      rfl
  have hx_conj' (i : Fin (k + 1)) (e' : E') :
      x' i * e' * (x' i)⁻¹ = Φ' (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) e' := by
    have hhom :
        (MulAut.conj (x' i)).toMonoidHom =
          (Φ' (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).toMonoidHom := by
      refine SemidirectProduct.hom_ext ?_ (multInt_hom_ext ?_)
      · refine MonoidHom.ext fun e ↦ ?_
        induction i using Fin.lastCases with
        | last =>
          simp only [x', Fin.lastCases_last, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, hΦ'_apply, hstep_inl, Fin.val_last]
          rw [← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut]
          change SemidirectProduct.inl ((Φ a ^ (1 : ℤ)) e) = SemidirectProduct.inl (Φ a e)
          rw [zpow_one]
        | cast i₀ =>
          simp only [x', Fin.lastCases_castSucc, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, hΦ'_apply, hstep_inl, Fin.val_castSucc, ← map_inv, ← map_mul]
          rw [hx_conj i₀ e]
      · induction i using Fin.lastCases with
        | last =>
          simp [x', hΦ'_apply, hstep_inr1, a, wedge_self]
        | cast i₀ =>
          simp only [x', Fin.lastCases_castSucc, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, hΦ'_apply, hstep_inr1, Fin.val_castSucc]
          have hinr :
              (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ℤ)) *
                  (SemidirectProduct.inl (x i₀))⁻¹ *
                  (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ : E') =
                SemidirectProduct.inl (Φ a (x i₀)⁻¹) := by
            rw [← map_inv SemidirectProduct.inr, ← map_inv SemidirectProduct.inl,
              ← SemidirectProduct.inl_aut]
            change SemidirectProduct.inl ((Φ a ^ (1 : ℤ)) (x i₀)⁻¹) = _
            rw [zpow_one]
          have hxi :
              x i₀ * (Φ a (x i₀))⁻¹ =
                j (wedge (FreeGroup.of ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 (Nat.le_of_succ_le hk)⟩)
                  a) := by
            rw [hx_act i₀ a, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, ← map_inv,
              inv_wedge]
          calc
            SemidirectProduct.inl (x i₀) * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
                (SemidirectProduct.inl (x i₀))⁻¹
                = SemidirectProduct.inl (x i₀) *
                    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
                      (SemidirectProduct.inl (x i₀))⁻¹ *
                      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹) *
                    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
                  group
            _ = SemidirectProduct.inl (x i₀ * (Φ a (x i₀))⁻¹) *
                  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
                  rw [hinr, map_inv, ← map_mul]
            _ = SemidirectProduct.inl
                  (j (wedge (FreeGroup.of ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 (Nat.le_of_succ_le hk)⟩)
                    a)) * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by rw [hxi]
    exact DFunLike.congr_fun hhom e'
  exact ⟨E', inferInstance, j', hj', Φ', hpeiffer', hequiv', x', hx_conj', hx_act'⟩

private lemma exists_splitting_extension_fin (n : ℕ) :
    ∀ k (hk : k ≤ n),
      ∃ (E : Type) (_ : Group E)
        (j : NonabelianExteriorSquare (FreeGroup (Fin n)) →* E),
        Function.Injective j ∧
        ∃ (Φ : FreeGroup (Fin n) →* MulAut E),
          (∀ u e, j u * e * (j u)⁻¹ = Φ (commutatorHom u) e) ∧
          (∀ g u, Φ g (j u) = j (g • u)) ∧
          ∃ (x : Fin k → E),
            (∀ (i : Fin k) (e : E),
              x i * e * (x i)⁻¹ = Φ (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) e) ∧
            (∀ (i : Fin k) (g : FreeGroup (Fin n)),
              Φ g (x i) =
                j (wedge g (FreeGroup.of ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) * x i) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨NonabelianExteriorSquare (FreeGroup (Fin n)), inferInstance,
      MonoidHom.id _, Function.injective_id, conjAut, ?_, ?_, Fin.elim0, ?_, ?_⟩
    · intro u e
      change u * e * u⁻¹ = (commutatorHom u) • e
      exact (IsCrossedModule.peiffer (bdy := commutatorHom) u e).symm
    · intro g u
      rfl
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
  | succ k ih =>
    intro hk
    obtain ⟨E, _, j, hj, Φ, hpeiffer, hequiv, x, hx_conj, hx_act⟩ := ih (Nat.le_of_succ_le hk)
    exact semidirect_extension_step E j hj Φ hpeiffer hequiv k hk x hx_conj hx_act

private lemma injective_commutatorHom_freeGroup_fin (n : ℕ) :
    Function.Injective (commutatorHom (G := FreeGroup (Fin n))) := by
  obtain ⟨E, _, j, hj, Φ, _, hequiv, x, hx_conj, hx_act⟩ :=
    exists_splitting_extension_fin n n (le_refl n)
  let σ : FreeGroup (Fin n) →* E := FreeGroup.lift x
  have hΦ_conj (g : FreeGroup (Fin n)) (e : E) : Φ g e = σ g * e * (σ g)⁻¹ := by
    have hhom : Φ = (MulAut.conj (G := E)).comp σ := by
      refine FreeGroup.ext_hom _ _ fun i ↦ ?_
      ext e'
      simp only [MonoidHom.comp_apply, MulAut.conj_apply, σ, FreeGroup.lift_apply_of]
      exact (hx_conj i e').symm
    rw [hhom]
    rfl
  have hΦ_act (h : FreeGroup (Fin n)) : ∀ g : FreeGroup (Fin n),
      Φ g (σ h) = j (wedge g h) * σ h := by
    refine FreeGroup.induction_on h ?_ ?_ ?_ ?_
    · intro g
      rw [map_one, map_one, wedge_one_right, map_one, mul_one]
    · intro i g
      rw [FreeGroup.lift_apply_of]
      exact hx_act i g
    · intro i ih g
      rw [map_inv, FreeGroup.lift_apply_of]
      have hcomm : (x i)⁻¹ * j (wedge (FreeGroup.of i) g) =
          Φ (FreeGroup.of i)⁻¹ (j (wedge (FreeGroup.of i) g)) * (x i)⁻¹ := by
        rw [hΦ_conj (FreeGroup.of i)⁻¹, map_inv, FreeGroup.lift_apply_of, inv_inv,
          mul_inv_cancel_right]
      have hi : Φ g (x i) = j (wedge g (FreeGroup.of i)) * x i := by
        simpa [σ] using ih g
      calc
        Φ g (x i)⁻¹ = (Φ g (x i))⁻¹ := map_inv (Φ g) (x i)
        _ = (j (wedge g (FreeGroup.of i)) * x i)⁻¹ := by rw [hi]
        _ = (x i)⁻¹ * (j (wedge g (FreeGroup.of i)))⁻¹ := mul_inv_rev _ _
        _ = (x i)⁻¹ * j (wedge (FreeGroup.of i) g) := by rw [← map_inv, inv_wedge]
        _ = Φ (FreeGroup.of i)⁻¹ (j (wedge (FreeGroup.of i) g)) * (x i)⁻¹ := hcomm
        _ = j ((FreeGroup.of i)⁻¹ • wedge (FreeGroup.of i) g) * (x i)⁻¹ := by rw [hequiv]
        _ = j (wedge (FreeGroup.of i) ((FreeGroup.of i)⁻¹ * g * FreeGroup.of i)) * (x i)⁻¹ := by
              rw [smul_wedge, inv_inv, inv_mul_cancel, one_mul]
        _ = j (wedge g (FreeGroup.of i)⁻¹) * (x i)⁻¹ := by
              rw [wedge_inv_right, inv_wedge]
    · intro h₁ h₂ ih₁ ih₂ g
      rw [map_mul, map_mul, ih₁ g, ih₂ g]
      have hcomm : σ h₁ * j (wedge g h₂) = Φ h₁ (j (wedge g h₂)) * σ h₁ := by
        rw [hΦ_conj, inv_mul_cancel_right]
      calc
        j (wedge g h₁) * σ h₁ * (j (wedge g h₂) * σ h₂)
            = j (wedge g h₁) * (σ h₁ * j (wedge g h₂)) * σ h₂ := by simp only [mul_assoc]
        _ = j (wedge g h₁) * (Φ h₁ (j (wedge g h₂)) * σ h₁) * σ h₂ := by rw [hcomm]
        _ = (j (wedge g h₁) * j (h₁ • wedge g h₂)) * (σ h₁ * σ h₂) := by
              rw [hequiv]; simp only [mul_assoc]
        _ = j (wedge g (h₁ * h₂)) * (σ h₁ * σ h₂) := by
              rw [← map_mul, smul_wedge, ← wedge_mul_right]
  have hcomp : j = σ.comp commutatorHom := by
    refine hom_ext fun g h ↦ ?_
    rw [MonoidHom.comp_apply, commutatorHom_wedge, map_commutatorElement]
    apply mul_right_cancel (b := σ h)
    calc
      j (wedge g h) * σ h = Φ g (σ h) := (hΦ_act h g).symm
      _ = σ g * σ h * (σ g)⁻¹ := hΦ_conj g (σ h)
      _ = ⁅σ g, σ h⁆ * σ h := by rw [commutatorElement_def]; group
  intro t₁ t₂ ht
  apply hj
  rw [hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, ht]

/-- **Miller–Brown–Loday Free Group Theorem**: for any type $\alpha$, the commutator homomorphism
$\kappa_{F_\alpha} : F_\alpha \wedge F_\alpha \to_* F_\alpha$ on the free group
$F_\alpha = \mathrm{FreeGroup}(\alpha)$ is injective. -/
theorem injective_commutatorHom_freeGroup (α : Type*) :
    Function.Injective (commutatorHom (G := FreeGroup α)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro t ht
  obtain ⟨w, rfl⟩ := mkHom_surjective t
  obtain ⟨S, w₀, rfl⟩ := exists_fin_support_word w
  let e : S ≃ Fin S.card := Finset.equivFin S
  let φ : FreeGroup (Fin S.card) →* FreeGroup α :=
    (FreeGroup.map ((↑) : S → α)).comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom
  have hφ_inj : Function.Injective φ :=
    (FreeGroup.map_injective Subtype.val_injective).comp (FreeGroup.freeGroupCongr e.symm).injective
  let w₁ : FreeGroup (FreeGroup (Fin S.card) × FreeGroup (Fin S.card)) :=
    FreeGroup.map
      (Prod.map (FreeGroup.freeGroupCongr e).toMonoidHom (FreeGroup.freeGroupCongr e).toMonoidHom)
      w₀
  let t₁ : NonabelianExteriorSquare (FreeGroup (Fin S.card)) := mkHom w₁
  have hmap_t₁ :
      map φ t₁ = mkHom (FreeGroup.map (Prod.map (FreeGroup.map (↑)) (FreeGroup.map (↑))) w₀) := by
    have hcongr : ∀ z : FreeGroup S,
        FreeGroup.freeGroupCongr e.symm (FreeGroup.freeGroupCongr e z) = z := by
      intro z
      refine FreeGroup.induction_on z rfl (fun a ↦ ?_) (fun a _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
      · simp
      · simp
      · rw [map_mul, map_mul, h₁, h₂]
    dsimp only [t₁, w₁]
    rw [map_mkHom, FreeGroup.map.comp]
    refine congrArg (fun f ↦ mkHom (FreeGroup.map f w₀)) ?_
    funext p
    obtain ⟨u, v⟩ := p
    simp only [Function.comp_apply, Prod.map_apply, MulEquiv.coe_toMonoidHom, φ,
      MonoidHom.comp_apply]
    rw [hcongr u, hcongr v]
  have ht₁_ker : commutatorHom t₁ = 1 := by
    apply hφ_inj
    rw [map_one, ← MonoidHom.comp_apply φ commutatorHom, map_comp_commutatorHom,
      MonoidHom.comp_apply, hmap_t₁, ht]
  have ht₁_one : t₁ = 1 :=
    injective_commutatorHom_freeGroup_fin S.card (ht₁_ker.trans (map_one _).symm)
  rw [← hmap_t₁, ht₁_one, map_one]

/-- Canonical group isomorphism $F_\alpha \wedge F_\alpha \simeq_* [F_\alpha, F_\alpha]$ for any
free group $F_\alpha = \mathrm{FreeGroup}(\alpha)$, induced by `commutatorHom`. -/
noncomputable def freeGroupCommutatorMulEquiv (α : Type*) :
    NonabelianExteriorSquare (FreeGroup α) ≃* commutator (FreeGroup α) :=
  let f : NonabelianExteriorSquare (FreeGroup α) →* commutator (FreeGroup α) :=
    commutatorHom.codRestrict (commutator (FreeGroup α)) fun x ↦
      range_commutatorHom (G := FreeGroup α) ▸ ⟨x, rfl⟩
  MulEquiv.ofBijective f
    ⟨fun _ _ h ↦ injective_commutatorHom_freeGroup α (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       rw [← range_commutatorHom (G := FreeGroup α)] at hy
       obtain ⟨x, rfl⟩ := hy
       exact ⟨x, rfl⟩⟩

/-- Evaluation of `freeGroupCommutatorMulEquiv` on a pure exterior generator $g \wedge h$. -/
@[simp, grind =]
theorem freeGroupCommutatorMulEquiv_wedge (α : Type*) (g h : FreeGroup α) :
    freeGroupCommutatorMulEquiv α (wedge g h) =
      ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)⟩ :=
  Subtype.ext (commutatorHom_wedge g h)

/-- Underlying element in $\mathrm{FreeGroup}(\alpha)$ of
`freeGroupCommutatorMulEquiv α (wedge g h)`. -/
theorem coe_freeGroupCommutatorMulEquiv_wedge (α : Type*) (g h : FreeGroup α) :
    ((freeGroupCommutatorMulEquiv α (wedge g h) : commutator (FreeGroup α)) : FreeGroup α) =
      ⁅g, h⁆ :=
  commutatorHom_wedge g h

/-- Underlying element in $\mathrm{FreeGroup}(\alpha)$ of `freeGroupCommutatorMulEquiv α t`. -/
@[simp, grind =]
theorem coe_freeGroupCommutatorMulEquiv (α : Type*)
    (t : NonabelianExteriorSquare (FreeGroup α)) :
    ((freeGroupCommutatorMulEquiv α t : commutator (FreeGroup α)) : FreeGroup α) =
      commutatorHom t := by
  rfl

/-- Inverse evaluation of `freeGroupCommutatorMulEquiv` on a commutator $[g, h]$. -/
@[simp, grind =]
theorem freeGroupCommutatorMulEquiv_symm_commutatorElement (α : Type*) (g h : FreeGroup α) :
    (freeGroupCommutatorMulEquiv α).symm
        ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)⟩ =
      wedge g h := by
  apply (freeGroupCommutatorMulEquiv α).injective
  rw [MulEquiv.apply_symm_apply, freeGroupCommutatorMulEquiv_wedge]

end FreeGroupInjectivity

/-! ## 3. Free Presentation Quotient and Schur Multiplier Identification -/

section FreePresentationQuotient

private noncomputable def presProj {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) :
    (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) →* G :=
  QuotientGroup.lift ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆ π fun _ hx ↦
    Subgroup.commutator_le_right ⊤ π.ker hx

private lemma presProj_surjective {α : Type v} {G : Type u} [Group G]
    {π : FreeGroup α →* G} (hπ : Function.Surjective π) :
    Function.Surjective (presProj π) := fun g ↦ by
  obtain ⟨f, rfl⟩ := hπ g
  exact ⟨QuotientGroup.mk f, rfl⟩

private lemma presProj_ker_le_center {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) :
    (presProj π).ker ≤ Subgroup.center (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) :=
  fun q hq ↦ by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    refine Subgroup.mem_center_iff.mpr fun u ↦ ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective u
    exact QuotientGroup.commute_mk_iff.mpr (Subgroup.commutator_mem_commutator (mem_top f) hq)

private noncomputable def commutatorQuotPairing {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    G → G → commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) :=
  let s := Function.surjInv (presProj_surjective hπ)
  fun g₁ g₂ ↦
    ⟨⁅s g₁, s g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

private lemma commutatorQuotPairing_isCrossedAlternating {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    IsCrossedAlternating (commutatorQuotPairing π hπ) := by
  let p₀ := presProj π
  have hp₀_surj : Function.Surjective p₀ := presProj_surjective hπ
  have hp₀_ker : p₀.ker ≤ Subgroup.center _ := presProj_ker_le_center π
  let s := Function.surjInv hp₀_surj
  have hs : ∀ g, p₀ (s g) = g := Function.surjInv_eq hp₀_surj
  refine ⟨fun g₁ g₂ h ↦ Subtype.ext ?_, fun g h₁ h₂ ↦ Subtype.ext ?_,
    fun g ↦ Subtype.ext (commutatorElement_self _)⟩
  · change ⁅s (g₁ * g₂), s h⁆ = ⁅s (g₁ * g₂ * g₁⁻¹), s (g₁ * h * g₁⁻¹)⁆ * ⁅s g₁, s h⁆
    rw [MonoidHom.commutatorElement_eq_of_ker_le_center hp₀_ker
        (show p₀ (s (g₁ * g₂)) = p₀ (s g₁ * s g₂) by simp [hs]) rfl,
      MonoidHom.commutatorElement_eq_of_ker_le_center hp₀_ker
        (show p₀ (s (g₁ * g₂ * g₁⁻¹)) = p₀ (s g₁ * s g₂ * (s g₁)⁻¹) by simp [hs])
        (show p₀ (s (g₁ * h * g₁⁻¹)) = p₀ (s g₁ * s h * (s g₁)⁻¹) by simp [hs])]
    exact isCrossedAlternating_commutator.map_mul_left (s g₁) (s g₂) (s h)
  · change ⁅s g, s (h₁ * h₂)⁆ = ⁅s g, s h₁⁆ * ⁅s (h₁ * g * h₁⁻¹), s (h₁ * h₂ * h₁⁻¹)⁆
    rw [MonoidHom.commutatorElement_eq_of_ker_le_center hp₀_ker rfl
        (show p₀ (s (h₁ * h₂)) = p₀ (s h₁ * s h₂) by simp [hs]),
      MonoidHom.commutatorElement_eq_of_ker_le_center hp₀_ker
        (show p₀ (s (h₁ * g * h₁⁻¹)) = p₀ (s h₁ * s g * (s h₁)⁻¹) by simp [hs])
        (show p₀ (s (h₁ * h₂ * h₁⁻¹)) = p₀ (s h₁ * s h₂ * (s h₁)⁻¹) by simp [hs])]
    exact isCrossedAlternating_commutator.map_mul_right (s g) (s h₁) (s h₂)

private noncomputable def commutatorQuotHom {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    NonabelianExteriorSquare G →*
      commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) :=
  lift (commutatorQuotPairing π hπ) (commutatorQuotPairing_isCrossedAlternating π hπ)

private lemma commutatorQuotHom_wedge {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    commutatorQuotHom π hπ (wedge (π f₁) (π f₂)) =
      ⟨⁅QuotientGroup.mk f₁, QuotientGroup.mk f₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ := by
  dsimp only [commutatorQuotHom]
  rw [lift_wedge]
  apply Subtype.ext
  exact MonoidHom.commutatorElement_eq_of_ker_le_center (presProj_ker_le_center π)
    (Function.surjInv_eq (presProj_surjective hπ) (π f₁))
    (Function.surjInv_eq (presProj_surjective hπ) (π f₂))

/-- **Free Presentation Quotient Theorem**: for any free presentation
$\pi : \mathrm{FreeGroup}(\alpha) \twoheadrightarrow G$ of an arbitrary group $G$,
$G \wedge G$ is canonically isomorphic to $[F / [F, R], F / [F, R]]$, where $R = \ker(\pi)$. -/
noncomputable def commutatorQuotMulEquiv {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    NonabelianExteriorSquare G ≃*
      commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) := by
  let N := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆
  let q : FreeGroup α →* FreeGroup α ⧸ N := QuotientGroup.mk' N
  let qComm : commutator (FreeGroup α) →* commutator (FreeGroup α ⧸ N) :=
    (q.comp (commutator (FreeGroup α)).subtype).codRestrict _ fun c ↦ by
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
      exact ⟨c.1, c.2, rfl⟩
  have hcomp :
      (commutatorQuotHom π hπ).comp (map π) =
        qComm.comp (freeGroupCommutatorMulEquiv α).toMonoidHom := by
    refine hom_ext fun f₁ f₂ ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_wedge,
      commutatorQuotHom_wedge, freeGroupCommutatorMulEquiv_wedge]
    apply Subtype.ext
    change _ = q ⁅f₁, f₂⁆
    rw [map_commutatorElement]
    rfl
  have hsurj : Function.Surjective (commutatorQuotHom π hπ) := by
    have hqComm_surj : Function.Surjective qComm := by
      rintro ⟨y, hy⟩
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨⟨c, hc⟩, rfl⟩
    have hcomp_surj : Function.Surjective ((commutatorQuotHom π hπ).comp (map π)) := by
      rw [hcomp]
      exact hqComm_surj.comp (freeGroupCommutatorMulEquiv α).surjective
    intro y
    obtain ⟨x, hx⟩ := hcomp_surj y
    exact ⟨map π x, hx⟩
  have hinj : Function.Injective (commutatorQuotHom π hπ) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y, rfl⟩ := map_surjective hπ x
    have hy_mem : commutatorHom y ∈ ((map π).ker).map commutatorHom := by
      have hy_N : commutatorHom y ∈ N := by
        have hq0 : qComm (freeGroupCommutatorMulEquiv α y) = 1 := by
          have h := DFunLike.congr_fun hcomp y
          simpa [hx] using h.symm
        exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hq0)
      have hN_le : N ≤ ((map π).ker).map commutatorHom := by
        rw [Subgroup.commutator_le]
        intro f _ r hr
        refine ⟨wedge f r, ?_, commutatorHom_wedge f r⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_wedge, MonoidHom.mem_ker.mp hr,
          wedge_one_right]
      exact hN_le hy_N
    obtain ⟨y', hy'_ker, hy'_eq⟩ := hy_mem
    have hy_eq : y' = y := injective_commutatorHom_freeGroup α hy'_eq
    rw [← hy_eq]
    exact MonoidHom.mem_ker.mp hy'_ker
  exact MulEquiv.ofBijective (commutatorQuotHom π hπ) ⟨hinj, hsurj⟩

/-- Evaluation of `commutatorQuotMulEquiv` on a pure exterior generator
$\pi(f_1) \wedge \pi(f_2)$. -/
@[simp, grind =]
theorem commutatorQuotMulEquiv_wedge {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    commutatorQuotMulEquiv π hπ (wedge (π f₁) (π f₂)) =
      ⟨⁅QuotientGroup.mk f₁, QuotientGroup.mk f₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :=
  commutatorQuotHom_wedge π hπ f₁ f₂

/-- Underlying quotient element of `commutatorQuotMulEquiv π hπ (wedge (π f₁) (π f₂))`. -/
theorem coe_commutatorQuotMulEquiv_wedge {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    ((commutatorQuotMulEquiv π hπ (wedge (π f₁) (π f₂)) :
        commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆)) :
        FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) =
      ⁅QuotientGroup.mk (s := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) f₁,
        QuotientGroup.mk (s := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) f₂⁆ :=
  congrArg Subtype.val (commutatorQuotMulEquiv_wedge π hπ f₁ f₂)

/-- Inverse evaluation of `commutatorQuotMulEquiv` on a commutator class $[f_1, f_2]$ in
$F / [F, R]$. -/
@[simp, grind =]
theorem commutatorQuotMulEquiv_symm_commutatorElement {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    (commutatorQuotMulEquiv π hπ).symm
        ⟨⁅QuotientGroup.mk f₁, QuotientGroup.mk f₂⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ =
      wedge (π f₁) (π f₂) := by
  apply (commutatorQuotMulEquiv π hπ).injective
  rw [MulEquiv.apply_symm_apply, commutatorQuotMulEquiv_wedge]

/-- Compatibility of `commutatorQuotMulEquiv` with the canonical projection
$F / [F, R] \to_* G$ and `commutatorHom` ($G \wedge G \to_* G$). -/
theorem coe_commutatorQuotMulEquiv_comp_proj {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (t : NonabelianExteriorSquare G) :
    QuotientGroup.lift (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) π
        (fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx)
        (commutatorQuotMulEquiv π hπ t :
          FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) =
      commutatorHom t := by
  let p₀ := QuotientGroup.lift (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) π
    (fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx)
  have hhom :
      p₀.comp ((commutator _).subtype.comp (commutatorQuotMulEquiv π hπ).toMonoidHom) =
        commutatorHom := by
    refine hom_ext fun g₁ g₂ ↦ ?_
    obtain ⟨f₁, rfl⟩ := hπ g₁
    obtain ⟨f₂, rfl⟩ := hπ g₂
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      coe_commutatorQuotMulEquiv_wedge, commutatorHom_wedge, map_commutatorElement]
    rfl
  exact DFunLike.congr_fun hhom t

private noncomputable def hopfCentralExtSubgroupEquiv (G : Type u) [Group G] :
    (↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G)) ⧸
      ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆.subgroupOf
        ((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) ≃*
      ↥((QuotientGroup.lift
          (⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆)
          (FreeGroup.prod : FreeGroup G →* G)
          (fun _ hx ↦ Subgroup.commutator_le_right ⊤ _ hx)).ker ⊓
        commutator (FreeGroup G ⧸
          ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆)) := by
  let π : FreeGroup G →* G := FreeGroup.prod
  let N := ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆
  let qMap :
      ↥(π.ker ⊓ commutator (FreeGroup G)) →*
        ↥((QuotientGroup.lift N π fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx).ker ⊓
          commutator (FreeGroup G ⧸ N)) :=
    ((QuotientGroup.mk' N).comp (π.ker ⊓ commutator (FreeGroup G)).subtype).codRestrict _
      fun x ↦ ⟨x.2.1, by
        rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
        exact ⟨x.1, x.2.2, rfl⟩⟩
  have hker : qMap.ker = N.subgroupOf (π.ker ⊓ commutator (FreeGroup G)) := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x.1
  have hsurj : Function.Surjective qMap := by
    rintro ⟨y, hy_ker, hy_comm⟩
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)] at hy_comm
    obtain ⟨c, hc_comm, rfl⟩ := hy_comm
    exact ⟨⟨c, hy_ker, hc_comm⟩, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective qMap hsurj)

/-- **Hopf–Schur Kernel Identification**: for any group $G$, the kernel $\ker(\kappa_G)$ of the
commutator homomorphism $G \wedge G \to_* G$ is canonically isomorphic to
$\mathrm{Multiplicative}(M(G))$. -/
noncomputable def kerCommutatorHomMulEquiv (G : Type u) [Group G] :
    (commutatorHom (G := G)).ker ≃* Multiplicative (Group.SchurMultiplier G) :=
  let π : FreeGroup G →* G := FreeGroup.prod
  let hπ : Function.Surjective π := FreeGroup.prod_surjective
  let N := ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆
  let E₀ := FreeGroup G ⧸ N
  let p₀ : E₀ →* G := QuotientGroup.lift N π fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx
  let e := commutatorQuotMulEquiv π hπ
  let eKer : (commutatorHom (G := G)).ker ≃* ↥(p₀.ker ⊓ commutator E₀) :=
    { toFun := fun t ↦
        ⟨(e t.1 : E₀), ⟨by
          change p₀ (e t.1 : E₀) = 1
          rw [coe_commutatorQuotMulEquiv_comp_proj π hπ t.1]
          exact t.2, (e t.1).2⟩⟩
      invFun := fun y ↦
        ⟨e.symm ⟨y.1, y.2.2⟩, by
          change commutatorHom (e.symm ⟨y.1, y.2.2⟩) = 1
          rw [← coe_commutatorQuotMulEquiv_comp_proj π hπ (e.symm ⟨y.1, y.2.2⟩),
            e.apply_symm_apply]
          exact y.2.1⟩
      left_inv := fun t ↦ by
        apply Subtype.ext
        exact e.symm_apply_apply t.1
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg (fun z : commutator E₀ ↦ (z : E₀)) (e.apply_symm_apply ⟨y.1, y.2.2⟩)
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg (fun z : commutator E₀ ↦ (z : E₀)) (map_mul e x.1 y.1) }
  let eHopf := hopfCentralExtSubgroupEquiv G
  let hSchur :
      (↥(π.ker ⊓ commutator (FreeGroup G)) ⧸
        N.subgroupOf (π.ker ⊓ commutator (FreeGroup G))) ≃*
        Multiplicative (Group.SchurMultiplier G) :=
    let hopf := Group.SchurMultiplier.hopfFreeAddEquiv π hπ
    { toFun := fun x ↦ Multiplicative.ofAdd (hopf.symm (Additive.ofMul x))
      invFun := fun y ↦ Additive.toMul (hopf (Multiplicative.toAdd y))
      left_inv := fun x ↦ by
        simp only [toAdd_ofAdd, AddEquiv.apply_symm_apply, toMul_ofMul]
      right_inv := fun y ↦ by
        simp only [ofMul_toMul, AddEquiv.symm_apply_apply, ofAdd_toAdd]
      map_mul' := fun x₁ x₂ ↦ by
        simp only [ofMul_mul, map_add, ofAdd_add] }
  eKer.trans (eHopf.symm.trans hSchur)

/-- Characterization of `kerCommutatorHomMulEquiv G` via `Group.SchurMultiplier.hopfFreeAddEquiv`
and `commutatorQuotMulEquiv`: a kernel element $t \in \ker(\kappa_G)$ corresponds to the Hopf
class of $c \in \ker(\mathrm{FreeGroup.prod}) \cap [F, F]$ if and only if
`commutatorQuotMulEquiv` sends $t$ to `QuotientGroup.mk c.1`. -/
theorem hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquiv_iff (G : Type u) [Group G]
    (t : (commutatorHom (G := G)).ker)
    (c : ↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) :
    Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
        FreeGroup.prod_surjective (Multiplicative.toAdd (kerCommutatorHomMulEquiv G t)) =
      Additive.ofMul (QuotientGroup.mk c) ↔
      (commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective
          t.1 :
          FreeGroup G ⧸ ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆) =
        QuotientGroup.mk c.1 := by
  have heq :
      Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
          FreeGroup.prod_surjective (Multiplicative.toAdd (kerCommutatorHomMulEquiv G t)) =
        Additive.ofMul ((hopfCentralExtSubgroupEquiv G).symm
          ⟨(commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective
              t.1 : FreeGroup G ⧸ _),
            ⟨by
              change ((commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G)
                  FreeGroup.prod_surjective t.1 :
                  commutator (FreeGroup G ⧸
                    ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆)) :
                  FreeGroup G ⧸
                    ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆) ∈
                (QuotientGroup.lift _ (FreeGroup.prod : FreeGroup G →* G) _).ker
              rw [MonoidHom.mem_ker, coe_commutatorQuotMulEquiv_comp_proj]
              exact t.2,
             (commutatorQuotMulEquiv FreeGroup.prod FreeGroup.prod_surjective t.1).2⟩⟩) := by
    change Group.SchurMultiplier.hopfFreeAddEquiv FreeGroup.prod FreeGroup.prod_surjective
      ((Group.SchurMultiplier.hopfFreeAddEquiv FreeGroup.prod FreeGroup.prod_surjective).symm _) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [heq, Additive.ofMul.injective.eq_iff, ← (hopfCentralExtSubgroupEquiv G).apply_eq_iff_eq,
    MulEquiv.apply_symm_apply, Subtype.ext_iff]
  rfl

/-- Inverse evaluation of `kerCommutatorHomMulEquiv G` on the Hopf image of a cycle
$c \in \ker(\mathrm{FreeGroup.prod}) \cap [F, F]$. -/
theorem kerCommutatorHomMulEquiv_symm_hopfFreeAddEquiv_symm (G : Type u) [Group G]
    (c : ↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) :
    ((kerCommutatorHomMulEquiv G).symm
        (Multiplicative.ofAdd
          ((Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
              FreeGroup.prod_surjective).symm (Additive.ofMul (QuotientGroup.mk c)))) :
        NonabelianExteriorSquare G) =
      (commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G)
          FreeGroup.prod_surjective).symm
        ⟨QuotientGroup.mk c.1, by
          rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective
            ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆)]
          exact ⟨c.1, c.2.2, rfl⟩⟩ := by
  let x := Multiplicative.ofAdd
    ((Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
      FreeGroup.prod_surjective).symm (Additive.ofMul (QuotientGroup.mk c)))
  have hx := (hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquiv_iff G
    ((kerCommutatorHomMulEquiv G).symm x) c).mp (by
      rw [MulEquiv.apply_symm_apply]
      change Group.SchurMultiplier.hopfFreeAddEquiv FreeGroup.prod FreeGroup.prod_surjective
        ((Group.SchurMultiplier.hopfFreeAddEquiv FreeGroup.prod FreeGroup.prod_surjective).symm _) =
        _
      rw [AddEquiv.apply_symm_apply])
  apply (commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G)
    FreeGroup.prod_surjective).injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext hx

end FreePresentationQuotient

end NonabelianExteriorSquare

/-! ## 4. The Exterior Center `Group.exteriorCenter` and Capability -/

namespace Group

section ExteriorCenter

open NonabelianExteriorSquare PaperLib.NonabelianExteriorSquare

/-- The **exterior center** $Z^\wedge(G)$ of a group $G$: the subgroup consisting of elements
$g \in G$ such that $g \wedge h = 1$ in $G \wedge G$ for all $h \in G$. -/
def exteriorCenter (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∀ h : G, wedge g h = 1}
  one_mem' := fun h ↦ wedge_one_left h
  mul_mem' {a b} ha hb h := by
    rw [wedge_mul_left, ← smul_wedge, hb h, smul_one, ha h, mul_one]
  inv_mem' {a} ha h := by
    rw [wedge_inv_left, ha, inv_one]

/-- Definitional carrier characterization of `Group.exteriorCenter`. -/
theorem exteriorCenter_def (G : Type*) [Group G] :
    (exteriorCenter G : Set G) = {g : G | ∀ h : G, wedge g h = 1} := by
  rfl

/-- Membership characterization for `Group.exteriorCenter G`. -/
@[simp, grind =]
theorem mem_exteriorCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ exteriorCenter G ↔ ∀ h : G, wedge g h = 1 := by
  rfl

/-- The exterior center $Z^\wedge(G)$ is contained in the center $Z(G)$. -/
theorem exteriorCenter_le_center (G : Type*) [Group G] :
    exteriorCenter G ≤ Subgroup.center G := fun g hg ↦
  Subgroup.mem_center_iff.mpr fun h ↦
    (commutatorElement_eq_one_iff_mul_comm.mp
      (by rw [← commutatorHom_wedge, mem_exteriorCenter_iff.mp hg h, map_one])).symm

/-- The exterior center $Z^\wedge(G)$ is a normal subgroup of $G$. -/
instance instNormalExteriorCenter (G : Type*) [Group G] : (exteriorCenter G).Normal :=
  Subgroup.normal_of_le_center (exteriorCenter_le_center G)

/-- A group isomorphism preserves and reflects membership in `Group.exteriorCenter`. -/
theorem mem_exteriorCenter_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {g : G} : e g ∈ exteriorCenter H ↔ g ∈ exteriorCenter G := by
  simp only [mem_exteriorCenter_iff]
  refine ⟨fun hg h ↦ ?_, fun hg h' ↦ ?_⟩
  · apply (mapEquiv e).injective
    rw [map_one, mapEquiv_apply, map_wedge]
    exact hg (e h)
  · obtain ⟨h, rfl⟩ := e.surjective h'
    rw [← MulEquiv.coe_toMonoidHom e, ← map_wedge, hg h, map_one]

/-- The exterior center is invariant under group isomorphisms:
$e(Z^\wedge(G)) = Z^\wedge(H)$. -/
theorem exteriorCenter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (exteriorCenter G).map e.toMonoidHom = exteriorCenter H := by
  ext h
  refine ⟨?_, fun hh ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact (mem_exteriorCenter_map_iff e).mpr hg
  · obtain ⟨g, rfl⟩ := e.surjective h
    exact ⟨g, (mem_exteriorCenter_map_iff e).mp hh, rfl⟩

/-- **Ellis–Beyl–Tappe Coincidence Theorem**: for any group $G$, the exterior center
$Z^\wedge(G)$ equals the Beyl–Tappe epicenter $Z^*(G)$. -/
theorem exteriorCenter_eq_epicenter (G : Type*) [Group G] :
    exteriorCenter G = epicenter G := by
  let π : FreeGroup G →* G := FreeGroup.prod
  have hπ : Function.Surjective π := FreeGroup.prod_surjective
  let N := ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆
  let E₀ := FreeGroup G ⧸ N
  let p₀ : E₀ →* G := QuotientGroup.lift N π fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx
  have hp₀_surj : Function.Surjective p₀ := fun g ↦
    ⟨QuotientGroup.mk (FreeGroup.of g), by
      change π (FreeGroup.of g) = g
      exact FreeGroup.prod.of⟩
  have hp₀_ker : p₀.ker ≤ Subgroup.center E₀ := fun q hq ↦ by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    refine Subgroup.mem_center_iff.mpr fun u ↦ ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective u
    exact QuotientGroup.commute_mk_iff.mpr (Subgroup.commutator_mem_commutator (mem_top f) hq)
  rw [epicenter_eq_map_center_free_quotient G π hπ]
  ext g
  let u : E₀ := QuotientGroup.mk (FreeGroup.of g)
  have hu : p₀ u = g := by
    change π (FreeGroup.of g) = g
    simp [π]
  have hmem_map : g ∈ (Subgroup.center E₀).map p₀ ↔ u ∈ Subgroup.center E₀ := by
    refine ⟨?_, fun hu_cen ↦ ⟨u, hu_cen, hu⟩⟩
    rintro ⟨z, hz_cen, hz_eq⟩
    have hdiff : u * z⁻¹ ∈ Subgroup.center E₀ := hp₀_ker <| by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hu, hz_eq, mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using mul_mem hdiff hz_cen
  have hcen_iff :
      u ∈ Subgroup.center E₀ ↔
        ∀ h : G, ⁅QuotientGroup.mk (s := N) (FreeGroup.of g),
          QuotientGroup.mk (s := N) (FreeGroup.of h)⁆ = 1 := by
    refine ⟨fun hu_cen h ↦ commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp hu_cen _).symm,
      fun hcomm ↦ Subgroup.mem_center_iff.mpr fun v ↦ ?_⟩
    let h := p₀ v
    have hc : ⁅u, v⁆ = 1 := by
      rw [MonoidHom.commutatorElement_eq_of_ker_le_center hp₀_ker rfl
        (show p₀ v = p₀ (QuotientGroup.mk (FreeGroup.of h)) by
          change p₀ v = π (FreeGroup.of h)
          rw [FreeGroup.prod.of])]
      exact hcomm h
    exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm
  have hwedge_iff :
      (∀ h : G, wedge g h = 1) ↔
        ∀ h : G, ⁅QuotientGroup.mk (s := N) (FreeGroup.of g),
          QuotientGroup.mk (s := N) (FreeGroup.of h)⁆ = 1 := by
    refine forall_congr' fun h ↦ ?_
    have heq := commutatorQuotMulEquiv_wedge π hπ (FreeGroup.of g) (FreeGroup.of h)
    have hpg : π (FreeGroup.of g) = g := FreeGroup.prod.of
    have hph : π (FreeGroup.of h) = h := FreeGroup.prod.of
    rw [hpg, hph] at heq
    constructor
    · intro hw
      have := congrArg (fun x : commutator E₀ ↦ (x : E₀)) heq
      rw [hw, map_one, OneMemClass.coe_one] at this
      exact this.symm
    · intro hc
      apply (commutatorQuotMulEquiv π hπ).injective
      rw [map_one]
      exact heq.trans (Subtype.ext hc)
  rw [mem_exteriorCenter_iff, hwedge_iff, ← hcen_iff, ← hmem_map]

/-- **Exterior Center Capability Criterion**: a group $G$ is capable if and only if its exterior
center $Z^\wedge(G)$ is trivial. -/
theorem isCapable_iff_exteriorCenter_eq_bot {G : Type u} [Group G] :
    IsCapable G ↔ exteriorCenter G = ⊥ := by
  rw [isCapable_iff_epicenter_eq_bot, exteriorCenter_eq_epicenter]

/-- If $G / N$ is capable for a normal subgroup $N \trianglelefteq G$, then
$Z^\wedge(G) \le N$. -/
theorem exteriorCenter_le_of_isCapable_quotient {G : Type u} [Group G]
    {N : Subgroup G} [N.Normal] (hcap : IsCapable (G ⧸ N)) :
    exteriorCenter G ≤ N := by
  rw [exteriorCenter_eq_epicenter]
  exact epicenter_le_of_isCapable_quotient hcap

/-- For any cyclic group $G$, the exterior center equals the whole group: $Z^\wedge(G) = \top$. -/
theorem exteriorCenter_eq_top_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    exteriorCenter G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have hpow_right : ∀ n : ℕ, wedge a (a ^ n) = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, wedge_one_right]
    | succ n ih =>
      rw [pow_succ, wedge_mul_right, ih, one_mul]
      have hcomm : a ^ n * a * (a ^ n)⁻¹ = a := by
        rw [← pow_succ, pow_succ', mul_inv_cancel_right]
      rw [hcomm, wedge_self]
  have hzpow_right : ∀ m : ℤ, wedge a (a ^ m) = 1 := by
    intro m
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hpow_right n
    | negSucc n =>
      rw [zpow_negSucc, wedge_inv_right]
      have hcomm : (a ^ (n + 1))⁻¹ * a * a ^ (n + 1) = a := by
        rw [mul_assoc, (Commute.pow_right (Commute.refl a) (n + 1)).eq, inv_mul_cancel_left]
      rw [hcomm, hpow_right, inv_one]
  have hleft_nat : ∀ (n : ℕ) (m : ℤ), wedge (a ^ n) (a ^ m) = 1 := by
    intro n m
    induction n with
    | zero => rw [pow_zero, wedge_one_left]
    | succ n ih =>
      rw [pow_succ', wedge_mul_left]
      have ha1 : a * a ^ n * a⁻¹ = a ^ n := by
        rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      have ha2 : a * a ^ m * a⁻¹ = a ^ m := by
        rw [Commute.eq (Commute.zpow_right (Commute.refl a) m), mul_inv_cancel_right]
      rw [ha1, ha2, ih, hzpow_right, one_mul]
  have hleft_zpow : ∀ k m : ℤ, wedge (a ^ k) (a ^ m) = 1 := by
    intro k m
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hleft_nat n m
    | negSucc n =>
      rw [zpow_negSucc, wedge_inv_left]
      have ha2 : (a ^ (n + 1))⁻¹ * a ^ m * a ^ (n + 1) = a ^ m := by
        rw [mul_assoc, (((Commute.refl a).pow_left (n + 1)).zpow_right m).symm.eq,
          inv_mul_cancel_left]
      rw [ha2, hleft_nat, inv_one]
  rw [mem_exteriorCenter_iff]
  intro h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha g)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha h)
  exact hleft_zpow k m

end ExteriorCenter

section Witnesses

private def dihedralEightToFourHom : DihedralGroup 8 →* DihedralGroup 4 where
  toFun
    | .r i => DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
    | .sr i => DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
  map_one' := rfl
  map_mul' a b := by
    cases a with
    | r i =>
      cases b with
      | r j =>
        change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (i + j)) =
          DihedralGroup.r _ * DihedralGroup.r _
        rw [map_add]
        rfl
      | sr j =>
        change DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j - i)) =
          DihedralGroup.r _ * DihedralGroup.sr _
        rw [map_sub]
        rfl
    | sr i =>
      cases b with
      | r j =>
        change DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (i + j)) =
          DihedralGroup.sr _ * DihedralGroup.r _
        rw [map_add]
        rfl
      | sr j =>
        change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j - i)) =
          DihedralGroup.sr _ * DihedralGroup.sr _
        rw [map_sub]
        rfl

private lemma surjective_dihedralEightToFourHom :
    Function.Surjective dihedralEightToFourHom := by
  intro y
  cases y with
  | r j =>
    refine ⟨DihedralGroup.r (j.val : ZMod 8), ?_⟩
    change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j.val : ZMod 8)) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  | sr j =>
    refine ⟨DihedralGroup.sr (j.val : ZMod 8), ?_⟩
    change DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j.val : ZMod 8)) = _
    rw [map_natCast, ZMod.natCast_zmod_val]

private lemma center_dihedralEight_eq_ker :
    Subgroup.center (DihedralGroup 8) = dihedralEightToFourHom.ker := by
  ext g
  rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  constructor
  · intro hg
    cases g with
    | r i =>
      have hsr := hg (.sr 0)
      rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at hsr
      have hi : (0 : ZMod 8) + i = 0 - i := DihedralGroup.sr.inj hsr
      change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i) = DihedralGroup.r 0
      congr 1
      fin_cases i <;> revert hi <;> decide
    | sr i =>
      have hr := hg (.r 1)
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hr
      have h := DihedralGroup.sr.inj hr
      fin_cases i <;> revert h <;> decide
  · intro hg y
    cases g with
    | sr i =>
      change DihedralGroup.sr _ = DihedralGroup.r 0 at hg
      cases hg
    | r i =>
      have hi0 : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i = 0 :=
        DihedralGroup.r.inj hg
      rw [← ZMod.natCast_zmod_val i, map_natCast, ZMod.natCast_eq_zero_iff] at hi0
      have hlt : i.val < 8 := ZMod.val_lt i
      have hi : i = 0 ∨ i = 4 := by
        rcases (by omega : i.val = 0 ∨ i.val = 4) with h0 | h4
        · exact Or.inl (by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero])
        · exact Or.inr (by rw [← ZMod.natCast_zmod_val i, h4]; rfl)
      rcases hi with rfl | rfl
      · rw [show DihedralGroup.r (0 : ZMod 8) = 1 from rfl, one_mul, mul_one]
      · cases y with
        | r j =>
          change DihedralGroup.r (j + 4) = DihedralGroup.r (4 + j)
          rw [add_comm]
        | sr j =>
          change DihedralGroup.sr (j + 4) = DihedralGroup.sr (j - 4)
          congr 1
          fin_cases j <;> decide

/-- Negative witness: the exterior center of $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ is trivial. -/
theorem exteriorCenter_perm_fin_three :
    exteriorCenter (Equiv.Perm (Fin 3)) = ⊥ :=
  isCapable_iff_exteriorCenter_eq_bot.mp inferInstance

/-- Negative witness: the exterior center of $D_8 = \mathrm{DihedralGroup}\, 4$ is trivial. -/
theorem exteriorCenter_dihedralGroup_four :
    exteriorCenter (DihedralGroup 4) = ⊥ := by
  have hcap : IsCapable (DihedralGroup 4) :=
    ⟨⟨DihedralGroup 8, inferInstance,
      ⟨(QuotientGroup.quotientMulEquivOfEq center_dihedralEight_eq_ker).trans
        (QuotientGroup.quotientKerEquivOfSurjective dihedralEightToFourHom
          surjective_dihedralEightToFourHom)⟩⟩⟩
  exact isCapable_iff_exteriorCenter_eq_bot.mp hcap

/-- Positive cyclic witness: $Z^\wedge(\mathbb{Z}/4\mathbb{Z}) = \top$. -/
theorem exteriorCenter_multiplicative_zmod_four :
    exteriorCenter (Multiplicative (ZMod 4)) = ⊤ :=
  exteriorCenter_eq_top_of_isCyclic (Multiplicative (ZMod 4))

/-- Nontrivial proper exterior center witness: on
$G = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, the exterior center satisfies
$\bot < Z^\wedge(G) < \top$. -/
theorem exteriorCenter_zmod_four_prod_zmod_two_witness :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
    ⊥ < exteriorCenter G ∧ exteriorCenter G < ⊤ := by
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let x : G := (Multiplicative.ofAdd (1 : ZMod 4), 1)
  let z : G := (Multiplicative.ofAdd (2 : ZMod 4), 1)
  have hz_eq : z = x * x := by
    apply Prod.ext
    · change Multiplicative.ofAdd (2 : ZMod 4) =
        Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4)
      rw [← ofAdd_add]
      rfl
    · rfl
  have hz_mem : z ∈ exteriorCenter G := by
    rw [mem_exteriorCenter_iff]
    intro ⟨h₁, h₂⟩
    have hsplit : (h₁, h₂) = (h₁, (1 : Multiplicative (ZMod 2))) * (1, h₂) := by
      ext <;> simp
    rw [hsplit, NonabelianExteriorSquare.wedge_mul_right_of_commGroup]
    have h1 : NonabelianExteriorSquare.wedge z (h₁, (1 : Multiplicative (ZMod 2))) = 1 := by
      have hx1 : (h₁, (1 : Multiplicative (ZMod 2))) = x ^ h₁.toAdd.val := by
        apply Prod.ext
        · change h₁ = Multiplicative.ofAdd (1 : ZMod 4) ^ h₁.toAdd.val
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
        · change (1 : Multiplicative (ZMod 2)) =
            (MonoidHom.snd (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)))
              (x ^ h₁.toAdd.val)
          rw [map_pow]
          simp [x]
      have hz2 : z = x ^ 2 := by rw [hz_eq, sq]
      rw [hz2, hx1]
      have hpow_l : ∀ m : ℕ, NonabelianExteriorSquare.wedge (x ^ m) (x ^ h₁.toAdd.val) =
          (NonabelianExteriorSquare.wedge x (x ^ h₁.toAdd.val)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup, ih, pow_succ]
      have hpow_r : ∀ k : ℕ, NonabelianExteriorSquare.wedge x (x ^ k) = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, NonabelianExteriorSquare.wedge_mul_right_of_commGroup, ih,
            NonabelianExteriorSquare.wedge_self, mul_one]
      rw [hpow_l, hpow_r, one_pow]
    have h2 : NonabelianExteriorSquare.wedge z (1, h₂) = 1 := by
      have hh2 : (1, h₂) * ((1 : Multiplicative (ZMod 4)), h₂) = 1 := by
        apply Prod.ext
        · simp
        · change h₂ * h₂ = 1
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_one]
          fin_cases h₂ <;> decide
      rw [hz_eq, NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup,
        ← NonabelianExteriorSquare.wedge_mul_right_of_commGroup, hh2,
        NonabelianExteriorSquare.wedge_one_right]
    rw [h1, h2, mul_one]
  have hz_ne : z ≠ 1 := by decide
  have hx_not : x ∉ exteriorCenter G := by
    rw [mem_exteriorCenter_iff]
    intro hx
    let cHom : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    let f : (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) →
        (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) → Multiplicative (ZMod 2) :=
      fun a b ↦
        Multiplicative.ofAdd (cHom a.1.toAdd * b.2.toAdd - cHom b.1.toAdd * a.2.toAdd)
    have hf : IsCrossedAlternating f := by
      refine isCrossedAlternating_iff.mpr ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [f]
        simp only [mul_inv_cancel_comm, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add]
        rw [← ofAdd_add]
        congr 1
        ring
      · dsimp only [f]
        simp only [mul_inv_cancel_comm, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add]
        rw [← ofAdd_add]
        congr 1
        ring
      · dsimp only [f]
        rw [mul_comm (cHom a.1.toAdd), sub_self, ofAdd_zero]
    have hev := congrArg (NonabelianExteriorSquare.lift f hf) (hx (1, Multiplicative.ofAdd 1))
    rw [NonabelianExteriorSquare.lift_wedge, MonoidHom.map_one] at hev
    dsimp only [f, x] at hev
    rw [toAdd_ofAdd, toAdd_one, toAdd_one, toAdd_ofAdd] at hev
    revert hev
    decide
  exact ⟨lt_of_le_of_ne bot_le fun hbot ↦ hz_ne (Subgroup.mem_bot.mp (hbot ▸ hz_mem)),
    lt_of_le_of_ne le_top fun htop ↦ hx_not (htop.symm ▸ Subgroup.mem_top x)⟩

end Witnesses

end Group

end
