module

public import PaperLib.GroupTheory.ArithmeticLattice.Congruence
public import PaperLib.GroupTheory.Coset.DoubleCoset.Quotient
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Diagonal

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.RingTheory.RootsOfUnity.Congruence

/-!
# Adelic Shimura Quotients, Hecke Correspondences, and Borel Neatness

This module formalizes adelic Shimura double quotients, unconditional double-coset component and
fiber decompositions, level-tower projections, Hecke correspondence spans, and Borel neatness on
arithmetic subgroups of `GL(I, ℤ)`:

1. **Hecke levels and coset fiber degrees** (`Subgroup`): `K.heckeInterLevel g`,
   `K.adelicHeckeDegree g`, and exact fiber cardinality on `Gf ⧸ K.heckeInterLevel g → Gf ⧸ K`.
2. **Adelic Shimura quotients, fibers, and Hecke spans** (`TauCeti`): `adelicShimuraSetoid`,
   `AdelicShimuraQuotient`, `adelicCongruenceSubgroup` (with restricted-product specialization),
   `adelicRightTrans`, `adelicTowerProj`, `adelicComponentMap`, `adelicComponentFiberEquiv`,
   `adelicShimuraQuotientEquivSigma`, and `adelicHeckeShiftEquiv`.
3. **Borel neatness and Jordan separation** (`Matrix.GeneralLinearGroup`): `eigenvalueUnits`,
   `IsBorelNeatElem`, `IsBorelNeat`, torsion-freeness and free actions, neatness of
   `principalCongruenceSubgroupZMod I N` (`3 ≤ N`), sharpness at `N = 2`, and `jordanNegUnipotent`.

## Main declarations
* `Subgroup.heckeInterLevel`, `Subgroup.adelicHeckeDegree`,
  `Subgroup.card_fiber_quotientMapOfLE_heckeInterLevel`.
* `TauCeti.adelicShimuraSetoid`, `TauCeti.AdelicShimuraQuotient`, `TauCeti.adelicShimuraMk`,
  `TauCeti.adelicCongruenceSubgroup`,
  `TauCeti.adelicCongruenceSubgroup_rationalDiagonal_integralSubgroup_one`,
  `TauCeti.adelicRightTrans`, `TauCeti.adelicTowerProj`, `TauCeti.adelicComponentMap`,
  `TauCeti.adelicComponentEquivOfUnique`, `TauCeti.adelicComponentFiberEquiv`,
  `TauCeti.adelicShimuraQuotientEquivSigma`, `TauCeti.adelicShimuraQuotientEquivSigmaOut`,
  `TauCeti.card_fiber_adelicTowerProj_le`, `TauCeti.adelicHeckeShiftEquiv`,
  `TauCeti.adelicTowerProj_comp_adelicHeckeShiftEquiv`.
* `Matrix.GeneralLinearGroup.eigenvalueUnits`, `Matrix.GeneralLinearGroup.IsBorelNeatElem`,
  `Matrix.GeneralLinearGroup.IsBorelNeat`, `Matrix.GeneralLinearGroup.IsBorelNeat.isMulTorsionFree`,
  `Matrix.GeneralLinearGroup.IsBorelNeat.stabilizer_eq_bot_of_finite_stabilizer`,
  `Matrix.GeneralLinearGroup.isBorelNeat_principalCongruenceSubgroupZMod`,
  `Matrix.GeneralLinearGroup.not_isBorelNeat_principalCongruenceSubgroupZMod_fin_two_two`,
  `Matrix.GeneralLinearGroup.jordanNegUnipotent`,
  `Matrix.GeneralLinearGroup.isMulTorsionFree_zpowers_jordanNegUnipotent`,
  `Matrix.GeneralLinearGroup.infinite_zpowers_jordanNegUnipotent`,
  `Matrix.GeneralLinearGroup.not_isBorelNeat_zpowers_jordanNegUnipotent`.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Pointwise RestrictedProduct

/-! ### Hecke intersection levels and coset fiber degrees -/

namespace Subgroup

section HeckeLevel
variable {Gf : Type*} [Group Gf]

/-- The Hecke intersection level subgroup $K_g = K \cap g K g^{-1} \le G_f$. -/
def heckeInterLevel (K : Subgroup Gf) (g : Gf) : Subgroup Gf :=
  K ⊓ K.map (MulAut.conj g).toMonoidHom

/-- Definitional unfolding of `Subgroup.heckeInterLevel`. -/
theorem heckeInterLevel_def (K : Subgroup Gf) (g : Gf) :
    K.heckeInterLevel g = K ⊓ K.map (MulAut.conj g).toMonoidHom := rfl

/-- Membership characterization $x \in K \cap g K g^{-1}$ iff $x \in K$ and
$g^{-1} x g \in K$. -/
@[simp, grind =] theorem mem_heckeInterLevel_iff {K : Subgroup Gf} {g x : Gf} :
    x ∈ K.heckeInterLevel g ↔ x ∈ K ∧ g⁻¹ * x * g ∈ K := by
  rw [heckeInterLevel_def, mem_inf, mem_map]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨g⁻¹ * x * g, h, by simp [MulAut.conj_apply]; group⟩⟩
  rintro ⟨k, hk, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hk

/-- The Hecke intersection level at $g = 1$ equals $K$. -/
@[simp] theorem heckeInterLevel_one (K : Subgroup Gf) : K.heckeInterLevel 1 = K := by ext x; simp

/-- Inclusion $K_g = K \cap g K g^{-1} \le K$. -/
theorem heckeInterLevel_le (K : Subgroup Gf) (g : Gf) : K.heckeInterLevel g ≤ K := inf_le_left

/-- Conjugation by $g^{-1}$ maps $K_g = K \cap g K g^{-1}$ into $K_{g^{-1}} = K \cap g^{-1} K g$. -/
theorem conj_inv_mem_heckeInterLevel_inv {K : Subgroup Gf} {g x : Gf}
    (hx : x ∈ K.heckeInterLevel g) : g⁻¹ * x * g ∈ K.heckeInterLevel g⁻¹ := by
  obtain ⟨hxK, hgxK⟩ := mem_heckeInterLevel_iff.mp hx
  exact mem_heckeInterLevel_iff.mpr ⟨hgxK, by simpa [mul_assoc] using hxK⟩

/-- The adelic Hecke degree $d_K(g) = [K : K \cap g K g^{-1}]$. -/
noncomputable def adelicHeckeDegree (K : Subgroup Gf) (g : Gf) : ℕ :=
  (K.heckeInterLevel g).relIndex K

/-- Definitional unfolding of `Subgroup.adelicHeckeDegree`. -/
theorem adelicHeckeDegree_def (K : Subgroup Gf) (g : Gf) :
    K.adelicHeckeDegree g = (K.heckeInterLevel g).relIndex K := rfl

/-- The adelic Hecke degree at $g = 1$ equals $1$. -/
@[simp] theorem adelicHeckeDegree_one (K : Subgroup Gf) : K.adelicHeckeDegree 1 = 1 := by
  simp [adelicHeckeDegree_def]

/-- For $H \le K$, every fiber of `quotientMapOfLE h : Gf ⧸ H → Gf ⧸ K` has cardinality
`H.relIndex K`. -/
theorem card_fiber_quotientMapOfLE_eq_relIndex {H K : Subgroup Gf} (h : H ≤ K) (hK : Gf ⧸ K) :
    Nat.card {c : Gf ⧸ H // quotientMapOfLE h c = hK} = H.relIndex K := by
  have h1 : ∀ c : Gf ⧸ H, (quotientEquivProdOfLE h c).1 = quotientMapOfLE h c := fun c ↦
    Quotient.inductionOn' c fun _ ↦ rfl
  let e₁ : {c : Gf ⧸ H // quotientMapOfLE h c = hK} ≃
      {c : Gf ⧸ H // (quotientEquivProdOfLE h c).1 = hK} :=
    Equiv.subtypeEquivRight fun c ↦ by rw [h1 c]
  let e₂ : {c : Gf ⧸ H // (quotientEquivProdOfLE h c).1 = hK} ≃ K ⧸ H.subgroupOf K :=
    { toFun := fun c ↦ (quotientEquivProdOfLE h c.1).2
      invFun := fun b ↦ ⟨(quotientEquivProdOfLE h).symm (hK, b), by rw [Equiv.apply_symm_apply]⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
        have hpair : (hK, (quotientEquivProdOfLE h c).2) = quotientEquivProdOfLE h c :=
          Prod.ext hc.symm rfl
        exact (congrArg (quotientEquivProdOfLE h).symm hpair).trans (Equiv.symm_apply_apply _ c)
      right_inv := fun b ↦ by
        change (quotientEquivProdOfLE h ((quotientEquivProdOfLE h).symm (hK, b))).2 = b
        rw [Equiv.apply_symm_apply] }
  rw [Nat.card_congr (e₁.trans e₂), relIndex, index_eq_card]

/-- Every fiber of $G_f / K_g \to G_f / K$ has exact cardinality $d_K(g) = [K : K_g]$. -/
theorem card_fiber_quotientMapOfLE_heckeInterLevel (K : Subgroup Gf) (g : Gf) (hK : Gf ⧸ K) :
    Nat.card {c : Gf ⧸ K.heckeInterLevel g //
      quotientMapOfLE (K.heckeInterLevel_le g) c = hK} = K.adelicHeckeDegree g :=
  card_fiber_quotientMapOfLE_eq_relIndex (K.heckeInterLevel_le g) hK
end HeckeLevel
end Subgroup

/-! ### Adelic Shimura double quotients, component fibers, and Hecke spans -/

namespace TauCeti

section AdelicQuotient
variable {Γ Gf : Type*} [Group Γ] [Group Gf]

/-- The diagonal left $\Gamma$-orbit setoid on $X \times (G_f / K)$ identifying $(x_1, c_1)$ and
$(x_2, c_2)$ when $(\gamma \cdot x_1, \iota(\gamma) \cdot c_1) = (x_2, c_2)$ for some
$\gamma \in \Gamma$. -/
def adelicShimuraSetoid (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf) :
    Setoid (X × (Gf ⧸ K)) where
  r p q := ∃ γ : Γ, γ • p.1 = q.1 ∧ ι γ • p.2 = q.2
  iseqv :=
    { refl := fun p ↦ ⟨1, one_smul Γ p.1, by rw [map_one, one_smul]⟩
      symm := fun ⟨γ, hx, hc⟩ ↦
        ⟨γ⁻¹, by rw [← hx, inv_smul_smul], by rw [← hc, map_inv, inv_smul_smul]⟩
      trans := fun ⟨γ₁, hx₁, hc₁⟩ ⟨γ₂, hx₂, hc₂⟩ ↦
        ⟨γ₂ * γ₁, by rw [mul_smul, hx₁, hx₂], by rw [map_mul, mul_smul, hc₁, hc₂]⟩ }

/-- Equivalence-relation characterization for `adelicShimuraSetoid`. -/
theorem adelicShimuraSetoid_rel_iff {ι : Γ →* Gf} {X : Type*} [MulAction Γ X]
    {K : Subgroup Gf} {p q : X × (Gf ⧸ K)} :
    (adelicShimuraSetoid ι X K).r p q ↔ ∃ γ : Γ, γ • p.1 = q.1 ∧ ι γ • p.2 = q.2 := Iff.rfl

/-- The *adelic Shimura quotient* $\mathrm{Sh}_K(\Gamma, X, \iota) =
\Gamma \backslash (X \times (G_f / K))$ at level $K \le G_f$. -/
def AdelicShimuraQuotient (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf) : Type _ :=
  Quotient (adelicShimuraSetoid ι X K)

/-- Quotient constructor sending $(x, c) \in X \times (G_f / K)$ to its diagonal $\Gamma$-orbit in
`AdelicShimuraQuotient ι X K`. -/
def adelicShimuraMk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf)
    (p : X × (Gf ⧸ K)) : AdelicShimuraQuotient ι X K :=
  Quotient.mk (adelicShimuraSetoid ι X K) p

/-- Definitional unfolding of `adelicShimuraMk`. -/
theorem adelicShimuraMk_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf)
    (p : X × (Gf ⧸ K)) :
    adelicShimuraMk ι X K p = Quotient.mk (adelicShimuraSetoid ι X K) p := rfl

/-- Two points of $X \times (G_f / K)$ have the same image in `AdelicShimuraQuotient ι X K`
iff they lie in the same diagonal $\Gamma$-orbit. -/
@[grind =] theorem adelicShimuraMk_eq_iff {ι : Γ →* Gf} {X : Type*} [MulAction Γ X]
    {K : Subgroup Gf} {p q : X × (Gf ⧸ K)} :
    adelicShimuraMk ι X K p = adelicShimuraMk ι X K q ↔
      ∃ γ : Γ, γ • p.1 = q.1 ∧ ι γ • p.2 = q.2 := Quotient.eq

/-- Surjectivity of `adelicShimuraMk`. -/
theorem adelicShimuraMk_surjective (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf) :
    Function.Surjective (adelicShimuraMk ι X K) := Quotient.mk_surjective

/-- Diagonal $\Gamma$-invariance of `adelicShimuraMk`. -/
@[simp] theorem diagonal_adelicShimuraMk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (γ : Γ) (x : X) (c : Gf ⧸ K) :
    adelicShimuraMk ι X K (γ • x, ι γ • c) = adelicShimuraMk ι X K (x, c) :=
  (adelicShimuraMk_eq_iff.mpr ⟨γ, rfl, rfl⟩).symm

/-- The *adelic congruence subgroup* $\Gamma_g(\iota, K) = \iota^{-1}(g K g^{-1}) \le \Gamma$ at
$g \in G_f$ and level $K \le G_f$. -/
def adelicCongruenceSubgroup (ι : Γ →* Gf) (K : Subgroup Gf) (g : Gf) : Subgroup Γ :=
  (K.map (MulAut.conj g).toMonoidHom).comap ι

/-- Definitional unfolding of `adelicCongruenceSubgroup`. -/
theorem adelicCongruenceSubgroup_def (ι : Γ →* Gf) (K : Subgroup Gf) (g : Gf) :
    adelicCongruenceSubgroup ι K g = (K.map (MulAut.conj g).toMonoidHom).comap ι := rfl

/-- Membership characterization $\gamma \in \Gamma_g(\iota, K)$ iff
$g^{-1} \iota(\gamma) g \in K$. -/
@[simp, grind =] theorem mem_adelicCongruenceSubgroup_iff {ι : Γ →* Gf} {K : Subgroup Gf}
    {g : Gf} {γ : Γ} :
    γ ∈ adelicCongruenceSubgroup ι K g ↔ g⁻¹ * ι γ * g ∈ K := by
  rw [adelicCongruenceSubgroup_def, Subgroup.mem_comap, Subgroup.mem_map]
  refine ⟨?_, fun h ↦ ⟨g⁻¹ * ι γ * g, h, by simp [MulAut.conj_apply]; group⟩⟩
  rintro ⟨k, hk, hgk⟩
  have h1 : g * k * g⁻¹ = ι γ := hgk
  simpa [← h1, mul_assoc] using hk

/-- At $g = 1$, the adelic congruence subgroup $\Gamma_1(\iota, K)$ equals $\iota^{-1}(K)$. -/
@[simp] theorem adelicCongruenceSubgroup_one (ι : Γ →* Gf) (K : Subgroup Gf) :
    adelicCongruenceSubgroup ι K 1 = K.comap ι := by ext γ; simp

/-- Pulling back `TauCeti.integralSubgroup U` along `TauCeti.rationalDiagonal φ U h` yields the
intersection $\bigcap_i \varphi_i^{-1}(U_i)$. -/
@[simp] theorem comap_rationalDiagonal_integralSubgroup
    {ι_idx : Type*} {G : ι_idx → Type*} [∀ i, Group (G i)]
    (φ : ∀ i, Γ →* G i) (U : ∀ i, Subgroup (G i))
    (h : ∀ γ : Γ, ∀ᶠ i in cofinite, φ i γ ∈ U i) :
    (integralSubgroup U).comap (rationalDiagonal φ U h) = ⨅ i, (U i).comap (φ i) := by ext γ; simp

/-- When $\iota = \iota_{\mathrm{diag}}$ is `TauCeti.rationalDiagonal` into a restricted product and
$K = \prod_i U_i$ is `TauCeti.integralSubgroup U`, $\Gamma_1(\iota_{\mathrm{diag}}, K) =
\bigcap_i \varphi_i^{-1}(U_i)$. -/
theorem adelicCongruenceSubgroup_rationalDiagonal_integralSubgroup_one
    {ι_idx : Type*} {G : ι_idx → Type*} [∀ i, Group (G i)]
    (φ : ∀ i, Γ →* G i) (U : ∀ i, Subgroup (G i))
    (h : ∀ γ : Γ, ∀ᶠ i in cofinite, φ i γ ∈ U i) :
    adelicCongruenceSubgroup (rationalDiagonal φ U h) (integralSubgroup U) 1 =
      ⨅ i, (U i).comap (φ i) := by simp

/-- Right-translation map $g K \mapsto (g t) K'$ on left-coset spaces when $t^{-1} K t \le K'$. -/
def cosetRightTrans {K K' : Subgroup Gf} (t : Gf)
    (ht : ∀ k ∈ K, t⁻¹ * k * t ∈ K') : Gf ⧸ K → Gf ⧸ K' :=
  Quotient.map' (· * t) fun g₁ g₂ hrel ↦ by
    rw [QuotientGroup.leftRel_apply] at hrel ⊢
    have hcalc : (g₁ * t)⁻¹ * (g₂ * t) = t⁻¹ * (g₁⁻¹ * g₂) * t := by group
    rw [hcalc]; exact ht _ hrel

/-- The *adelic right-translation morphism* $[\cdot\, t]_{K, K'} : \mathrm{Sh}_K(\Gamma, X, \iota)
\to \mathrm{Sh}_{K'}(\Gamma, X, \iota)$ when $t^{-1} K t \le K'$. -/
def adelicRightTrans (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] {K K' : Subgroup Gf} (t : Gf)
    (ht : ∀ k ∈ K, t⁻¹ * k * t ∈ K') :
    AdelicShimuraQuotient ι X K → AdelicShimuraQuotient ι X K' :=
  Quotient.map' (Prod.map id (cosetRightTrans t ht)) fun ⟨x₁, c₁⟩ ⟨x₂, c₂⟩ ⟨γ, hx, hc⟩ ↦ by
    refine ⟨γ, hx, ?_⟩; subst hc
    induction c₁ using QuotientGroup.induction_on with | _ g =>
    change (ι γ * (g * t) : Gf ⧸ K') = ((ι γ * g) * t : Gf ⧸ K'); rw [mul_assoc]

/-- Evaluation of `adelicRightTrans` on a quotient class `adelicShimuraMk ι X K (x, c)`. -/
theorem adelicRightTrans_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] {K K' : Subgroup Gf}
    (t : Gf) (ht : ∀ k ∈ K, t⁻¹ * k * t ∈ K') (x : X) (c : Gf ⧸ K) :
    adelicRightTrans ι X t ht (adelicShimuraMk ι X K (x, c)) =
      adelicShimuraMk ι X K' (x, cosetRightTrans t ht c) := rfl

/-- Evaluation of `adelicRightTrans` on a coset representative `(x, g)`. -/
@[simp, grind =] theorem adelicRightTrans_mk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K K' : Subgroup Gf} (t : Gf) (ht : ∀ k ∈ K, t⁻¹ * k * t ∈ K') (x : X) (g : Gf) :
    adelicRightTrans ι X t ht (adelicShimuraMk ι X K (x, g)) =
      adelicShimuraMk ι X K' (x, ((g * t : Gf) : Gf ⧸ K')) := rfl

/-- Right translation by $1 \in G_f$ at fixed level $K$ is the identity map. -/
@[simp] theorem adelicRightTrans_one (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] {K : Subgroup Gf}
    (ht : ∀ k ∈ K, (1 : Gf)⁻¹ * k * 1 ∈ K) : adelicRightTrans ι X 1 ht = id := by
  funext z; obtain ⟨⟨x, c⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
  induction c using QuotientGroup.induction_on with | _ g => simp

/-- Composition law $[\cdot\, t_2]_{K', K''} \circ [\cdot\, t_1]_{K, K'} =
[\cdot\, (t_1 t_2)]_{K, K''}$ for adelic right translations. -/
theorem adelicRightTrans_comp (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K K' K'' : Subgroup Gf} (t₁ t₂ : Gf)
    (ht₁ : ∀ k ∈ K, t₁⁻¹ * k * t₁ ∈ K') (ht₂ : ∀ k' ∈ K', t₂⁻¹ * k' * t₂ ∈ K'') :
    adelicRightTrans ι X t₂ ht₂ ∘ adelicRightTrans ι X t₁ ht₁ =
      adelicRightTrans ι X (t₁ * t₂) (fun k hk ↦ by
        have hcalc : (t₁ * t₂)⁻¹ * k * (t₁ * t₂) = t₂⁻¹ * (t₁⁻¹ * k * t₁) * t₂ := by group
        rw [hcalc]; exact ht₂ _ (ht₁ k hk)) := by
  funext z; obtain ⟨⟨x, c⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
  induction c using QuotientGroup.induction_on with | _ g => simp [mul_assoc]

/-- The *level-tower projection* $\pi_{K', K} : \mathrm{Sh}_{K'}(\Gamma, X, \iota) \to
\mathrm{Sh}_K(\Gamma, X, \iota)$ for $K' \le K$. -/
def adelicTowerProj (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] {K' K : Subgroup Gf} (h : K' ≤ K) :
    AdelicShimuraQuotient ι X K' → AdelicShimuraQuotient ι X K :=
  adelicRightTrans ι X 1 (fun k hk ↦ by simpa using h hk)

/-- Definitional unfolding of `adelicTowerProj` as right translation by $1 \in G_f$. -/
theorem adelicTowerProj_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] {K' K : Subgroup Gf}
    (h : K' ≤ K) :
    adelicTowerProj ι X h = adelicRightTrans ι X 1 (fun k hk ↦ by simpa using h hk) := rfl

/-- Evaluation of `adelicTowerProj` on a coset representative `(x, g)`. -/
@[simp, grind =] theorem adelicTowerProj_mk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) (x : X) (g : Gf) :
    adelicTowerProj ι X h (adelicShimuraMk ι X K' (x, g)) = adelicShimuraMk ι X K (x, g) := by
  simp [adelicTowerProj_def]

/-- Evaluation of `adelicTowerProj` on a coset `(x, c)` via `Subgroup.quotientMapOfLE`. -/
theorem adelicTowerProj_mk_coset (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) (x : X) (c : Gf ⧸ K') :
    adelicTowerProj ι X h (adelicShimuraMk ι X K' (x, c)) =
      adelicShimuraMk ι X K (x, Subgroup.quotientMapOfLE h c) := by
  induction c using QuotientGroup.induction_on with | _ g => exact adelicTowerProj_mk ι X h x g

/-- Every level-tower projection $\pi_{K', K}$ ($K' \le K$) is surjective. -/
theorem adelicTowerProj_surjective (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) : Function.Surjective (adelicTowerProj ι X h) := by
  intro z; obtain ⟨⟨x, c⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
  induction c using QuotientGroup.induction_on with | _ g =>
  exact ⟨adelicShimuraMk ι X K' (x, g), adelicTowerProj_mk ι X h x g⟩

private def towerFiberCover (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) (x : X) (hK : Gf ⧸ K)
    (c : {c : Gf ⧸ K' // Subgroup.quotientMapOfLE h c = hK}) :
    {w : AdelicShimuraQuotient ι X K' //
      adelicTowerProj ι X h w = adelicShimuraMk ι X K (x, hK)} :=
  ⟨adelicShimuraMk ι X K' (x, c.1), by rw [adelicTowerProj_mk_coset, c.2]⟩

private lemma towerFiberCover_surjective (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) (x : X) (hK : Gf ⧸ K) :
    Function.Surjective (towerFiberCover ι X h x hK) := by
  rintro ⟨w, hw⟩; obtain ⟨⟨x', c'⟩, rfl⟩ := adelicShimuraMk_surjective ι X K' w
  rw [adelicTowerProj_mk_coset, adelicShimuraMk_eq_iff] at hw
  obtain ⟨γ, rfl, hγc⟩ := hw
  have hmap : Subgroup.quotientMapOfLE h (ι γ • c') = hK := by
    induction c' using QuotientGroup.induction_on with | _ g' => exact hγc
  exact ⟨⟨ι γ • c', hmap⟩, Subtype.ext (diagonal_adelicShimuraMk ι X K' γ x' c')⟩

/-- When $K' \le K$ has finite relative index, every fiber of $\pi_{K', K}$ is finite. -/
theorem finite_fiber_adelicTowerProj (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) [K'.IsFiniteRelIndex K] (z : AdelicShimuraQuotient ι X K) :
    Finite {w : AdelicShimuraQuotient ι X K' // adelicTowerProj ι X h w = z} := by
  obtain ⟨⟨x, hK⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
  have : Finite {c : Gf ⧸ K' // Subgroup.quotientMapOfLE h c = hK} :=
    Nat.finite_of_card_ne_zero (Subgroup.card_fiber_quotientMapOfLE_eq_relIndex h hK ▸
      Subgroup.relIndex_ne_zero)
  exact Finite.of_surjective (towerFiberCover ι X h x hK) (towerFiberCover_surjective ι X h x hK)

/-- When $K' \le K$ has finite relative index, every fiber of $\pi_{K', K}$ has cardinality at most
$[K : K']$. -/
theorem card_fiber_adelicTowerProj_le (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    {K' K : Subgroup Gf} (h : K' ≤ K) [K'.IsFiniteRelIndex K] (z : AdelicShimuraQuotient ι X K) :
    Nat.card {w : AdelicShimuraQuotient ι X K' // adelicTowerProj ι X h w = z} ≤
      K'.relIndex K := by
  classical
  have := finite_fiber_adelicTowerProj ι X h z
  obtain ⟨⟨x, hK⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
  have : Finite {c : Gf ⧸ K' // Subgroup.quotientMapOfLE h c = hK} :=
    Nat.finite_of_card_ne_zero (Subgroup.card_fiber_quotientMapOfLE_eq_relIndex h hK ▸
      Subgroup.relIndex_ne_zero)
  let _ := Fintype.ofFinite {w : AdelicShimuraQuotient ι X K' //
    adelicTowerProj ι X h w = adelicShimuraMk ι X K (x, hK)}
  let _ := Fintype.ofFinite {c : Gf ⧸ K' // Subgroup.quotientMapOfLE h c = hK}
  rw [← Subgroup.card_fiber_quotientMapOfLE_eq_relIndex h hK,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ (towerFiberCover_surjective ι X h x hK)

/-- Explicit Hecke shift equivalence $\mathrm{Sh}_{K_g}(\Gamma, X, \iota) \xrightarrow{\sim}
\mathrm{Sh}_{K_{g^{-1}}}(\Gamma, X, \iota)$ induced by right translation by $g$. -/
def adelicHeckeShiftEquiv (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf) (g : Gf) :
    AdelicShimuraQuotient ι X (K.heckeInterLevel g) ≃
      AdelicShimuraQuotient ι X (K.heckeInterLevel g⁻¹) where
  toFun := adelicRightTrans ι X g (fun _ hx ↦ Subgroup.conj_inv_mem_heckeInterLevel_inv hx)
  invFun := adelicRightTrans ι X g⁻¹
    (fun _ hx ↦ by simpa using Subgroup.conj_inv_mem_heckeInterLevel_inv hx)
  left_inv z := by
    change (adelicRightTrans ι X g⁻¹ _ ∘ adelicRightTrans ι X g _) z = z
    rw [adelicRightTrans_comp]; simp [mul_inv_cancel]
  right_inv z := by
    change (adelicRightTrans ι X g _ ∘ adelicRightTrans ι X g⁻¹ _) z = z
    rw [adelicRightTrans_comp]; simp [inv_mul_cancel]

/-- Definitional unfolding of the forward map of `adelicHeckeShiftEquiv` as right translation by
$g$. -/
theorem adelicHeckeShiftEquiv_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (g : Gf) :
    (adelicHeckeShiftEquiv ι X K g :
      AdelicShimuraQuotient ι X (K.heckeInterLevel g) →
        AdelicShimuraQuotient ι X (K.heckeInterLevel g⁻¹)) =
      adelicRightTrans ι X g (fun _ hx ↦ Subgroup.conj_inv_mem_heckeInterLevel_inv hx) := rfl

/-- Evaluation of `adelicHeckeShiftEquiv` on a coset representative `(x, h)`. -/
@[simp, grind =] theorem adelicHeckeShiftEquiv_mk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (g : Gf) (x : X) (h : Gf) :
    adelicHeckeShiftEquiv ι X K g (adelicShimuraMk ι X (K.heckeInterLevel g) (x, h)) =
      adelicShimuraMk ι X (K.heckeInterLevel g⁻¹)
        (x, ((h * g : Gf) : Gf ⧸ K.heckeInterLevel g⁻¹)) := rfl

/-- Evaluation of `(adelicHeckeShiftEquiv ι X K g).symm` on a coset representative `(x, h)`. -/
@[simp, grind =] theorem adelicHeckeShiftEquiv_symm_mk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (g : Gf) (x : X) (h : Gf) :
    (adelicHeckeShiftEquiv ι X K g).symm (adelicShimuraMk ι X (K.heckeInterLevel g⁻¹) (x, h)) =
      adelicShimuraMk ι X (K.heckeInterLevel g)
        (x, ((h * g⁻¹ : Gf) : Gf ⧸ K.heckeInterLevel g)) := rfl

/-- Factorization $[\cdot\, g]_{K_g, K} = \pi_{K_{g^{-1}}, K} \circ [\cdot\, g]_{K_g, K_{g^{-1}}}$
of the right-leg Hecke correspondence morphism. -/
theorem adelicTowerProj_comp_adelicHeckeShiftEquiv (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (g : Gf) :
    adelicTowerProj ι X (K.heckeInterLevel_le g⁻¹) ∘ adelicHeckeShiftEquiv ι X K g =
      adelicRightTrans ι X g
        (fun _ hx ↦ K.heckeInterLevel_le g⁻¹ (Subgroup.conj_inv_mem_heckeInterLevel_inv hx)) := by
  rw [adelicTowerProj_def, adelicHeckeShiftEquiv_def, adelicRightTrans_comp]
  congr 1; exact mul_one g

/-- Canonical double-coset component map $c_K : \mathrm{Sh}_K(\Gamma, X, \iota) \to
\iota(\Gamma) \backslash G_f / K$. -/
def adelicComponentMap (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf)
    (z : AdelicShimuraQuotient ι X K) : DoubleCoset.Quotient (ι.range : Set Gf) K :=
  Quotient.liftOn' z
    (fun p : X × (Gf ⧸ K) ↦
      Quotient.liftOn' p.2 (fun g ↦ DoubleCoset.mk ι.range K g) fun g₁ g₂ hrel ↦
        DoubleCoset.eq.mpr ⟨1, ι.range.one_mem, g₁⁻¹ * g₂,
          QuotientGroup.leftRel_apply.mp hrel, by group⟩)
    fun ⟨x₁, c₁⟩ ⟨x₂, c₂⟩ ⟨γ, _, hc⟩ ↦ by
      subst hc; induction c₁ using QuotientGroup.induction_on with | _ g =>
      exact DoubleCoset.eq.mpr ⟨ι γ, ⟨γ, rfl⟩, 1, K.one_mem, by simp⟩

/-- Evaluation of `adelicComponentMap` on a quotient class `adelicShimuraMk ι X K (x, c)`. -/
theorem adelicComponentMap_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf)
    (x : X) (c : Gf ⧸ K) :
    adelicComponentMap ι X K (adelicShimuraMk ι X K (x, c)) =
      Quotient.liftOn' c (fun g ↦ DoubleCoset.mk ι.range K g) (fun g₁ g₂ hrel ↦
        DoubleCoset.eq.mpr ⟨1, ι.range.one_mem, g₁⁻¹ * g₂,
          QuotientGroup.leftRel_apply.mp hrel, by group⟩) := rfl

/-- Evaluation of `adelicComponentMap` on a coset representative `(x, g)`. -/
@[simp, grind =] theorem adelicComponentMap_mk (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (x : X) (g : Gf) :
    adelicComponentMap ι X K (adelicShimuraMk ι X K (x, g)) = DoubleCoset.mk ι.range K g := rfl

/-- When $X$ is nonempty, `adelicComponentMap` is surjective. -/
theorem adelicComponentMap_surjective (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] [Nonempty X]
    (K : Subgroup Gf) : Function.Surjective (adelicComponentMap ι X K) := fun q ↦
  q.inductionOn' fun g ↦ ⟨adelicShimuraMk ι X K (Classical.arbitrary X, g), rfl⟩

/-- Boundary witness: when $X$ is empty, `adelicComponentMap` is not surjective. -/
theorem not_surjective_adelicComponentMap_of_isEmpty (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    [IsEmpty X] (K : Subgroup Gf) : ¬ Function.Surjective (adelicComponentMap ι X K) := by
  intro hsurj
  obtain ⟨z, -⟩ := hsurj (DoubleCoset.mk ι.range K 1)
  obtain ⟨⟨x, -⟩, -⟩ := adelicShimuraMk_surjective ι X K z
  exact isEmptyElim x

/-- Constructive equivalence $\mathrm{Sh}_K(\Gamma, X, \iota) \simeq$
$\iota(\Gamma) \backslash G_f / K$ whenever $X$ has a unique element. -/
def adelicComponentEquivOfUnique (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] [Unique X]
    (K : Subgroup Gf) :
    AdelicShimuraQuotient ι X K ≃ DoubleCoset.Quotient (ι.range : Set Gf) K where
  toFun := adelicComponentMap ι X K
  invFun q := Quotient.liftOn' q (fun g ↦ adelicShimuraMk ι X K (default, g)) fun g₁ g₂ hrel ↦ by
    have hmem : g₂ ∈ DoubleCoset.doubleCoset g₁ (ι.range : Set Gf) K :=
      (doubleCosetMk_eq_mk_iff_mem ι.range K g₁ g₂).mp (Quotient.sound' hrel).symm
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    refine adelicShimuraMk_eq_iff.mpr ⟨γ, Unique.eq_default _, ?_⟩
    change (ι γ * g₁ : Gf ⧸ K) = (ι γ * g₁ * k : Gf ⧸ K)
    exact (QuotientGroup.mk_mul_of_mem (ι γ * g₁) hk).symm
  left_inv z := by
    obtain ⟨⟨x, c⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
    induction c using QuotientGroup.induction_on with | _ g =>
    change adelicShimuraMk ι X K (default, g) = adelicShimuraMk ι X K (x, g)
    rw [Unique.eq_default x]
  right_inv q := q.inductionOn' fun _ ↦ rfl

/-- Definitional unfolding of the forward map of `adelicComponentEquivOfUnique` as
`adelicComponentMap`. -/
theorem adelicComponentEquivOfUnique_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] [Unique X]
    (K : Subgroup Gf) :
    (adelicComponentEquivOfUnique ι X K :
      AdelicShimuraQuotient ι X K → DoubleCoset.Quotient (ι.range : Set Gf) K) =
      adelicComponentMap ι X K := rfl

/-- Pointwise evaluation of `adelicComponentEquivOfUnique` equals `adelicComponentMap`. -/
@[grind =] theorem adelicComponentEquivOfUnique_apply (ι : Γ →* Gf) (X : Type*)
    [MulAction Γ X] [Unique X] (K : Subgroup Gf) (z : AdelicShimuraQuotient ι X K) :
    adelicComponentEquivOfUnique ι X K z = adelicComponentMap ι X K z := rfl

/-- Evaluation of `(adelicComponentEquivOfUnique ι X K).symm` on a double-coset class
`DoubleCoset.mk ι.range K g`. -/
@[grind =] theorem adelicComponentEquivOfUnique_symm_mk (ι : Γ →* Gf) (X : Type*)
    [MulAction Γ X] [Unique X] (K : Subgroup Gf) (g : Gf) :
    (adelicComponentEquivOfUnique ι X K).symm (DoubleCoset.mk ι.range K g) =
      adelicShimuraMk ι X K (default, g) := rfl

/-- Forward map from $\Gamma_g(\iota, K) \backslash X$ into the component fiber over
$\iota(\Gamma) g K$. -/
def adelicFiberMap (ι : Γ →* Gf) (X : Type*) [MulAction Γ X] (K : Subgroup Gf) (g : Gf)
    (q : MulAction.orbitRel.Quotient (adelicCongruenceSubgroup ι K g) X) :
    {z : AdelicShimuraQuotient ι X K //
      adelicComponentMap ι X K z = DoubleCoset.mk ι.range K g} :=
  Quotient.liftOn' q (fun x ↦ ⟨adelicShimuraMk ι X K (x, g), rfl⟩) fun x₁ x₂ hrel ↦ by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := hrel; apply Subtype.ext
    refine (adelicShimuraMk_eq_iff.mpr ⟨γ, rfl, ?_⟩).symm
    change (ι γ * g : Gf ⧸ K) = (g : Gf ⧸ K); rw [QuotientGroup.eq]
    have hinv : g⁻¹ * (ι γ)⁻¹ * g ∈ K := by
      have hk := (adelicCongruenceSubgroup ι K g).inv_mem hγ
      rwa [mem_adelicCongruenceSubgroup_iff, map_inv] at hk
    simpa [mul_assoc] using hinv

/-- Unconditional equivalence between $\Gamma_g(\iota, K) \backslash X$ and the fiber of
`adelicComponentMap` over $\iota(\Gamma) g K$, without assuming injectivity of $\iota$ or
nonemptiness of $X$. -/
noncomputable def adelicComponentFiberEquiv (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (g : Gf) :
    MulAction.orbitRel.Quotient (adelicCongruenceSubgroup ι K g) X ≃
      {z : AdelicShimuraQuotient ι X K //
        adelicComponentMap ι X K z = DoubleCoset.mk ι.range K g} :=
  Equiv.ofBijective (adelicFiberMap ι X K g) <| by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn' with | _ x₁ =>
      induction q₂ using Quotient.inductionOn' with | _ x₂ =>
      have hmk : adelicShimuraMk ι X K (x₁, g) = adelicShimuraMk ι X K (x₂, g) :=
        congrArg Subtype.val h
      obtain ⟨γ, rfl, hc⟩ := adelicShimuraMk_eq_iff.mp hmk
      change (ι γ * g : Gf ⧸ K) = (g : Gf ⧸ K) at hc
      have hinvK : g⁻¹ * (ι γ)⁻¹ * g ∈ K := by simpa [mul_assoc] using QuotientGroup.eq.mp hc
      have hγ : γ ∈ adelicCongruenceSubgroup ι K g := by
        rw [mem_adelicCongruenceSubgroup_iff]; simpa [mul_assoc] using K.inv_mem hinvK
      exact Quotient.sound' ⟨⟨γ⁻¹, (adelicCongruenceSubgroup ι K g).inv_mem hγ⟩,
        inv_smul_smul γ x₁⟩
    · rintro ⟨z, hz⟩
      obtain ⟨⟨x', c'⟩, rfl⟩ := adelicShimuraMk_surjective ι X K z
      induction c' using QuotientGroup.induction_on with | _ g' =>
      have hmem : g' ∈ DoubleCoset.doubleCoset g (ι.range : Set Gf) K :=
        (doubleCosetMk_eq_mk_iff_mem ι.range K g g').mp hz
      obtain ⟨_, ⟨γ₀, rfl⟩, k₀, hk₀, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
      refine ⟨Quotient.mk'' (γ₀⁻¹ • x'), Subtype.ext ?_⟩
      change adelicShimuraMk ι X K (γ₀⁻¹ • x', g) =
        adelicShimuraMk ι X K (x', ((ι γ₀ * g * k₀ : Gf) : Gf ⧸ K))
      rw [QuotientGroup.mk_mul_of_mem (ι γ₀ * g) hk₀]
      exact adelicShimuraMk_eq_iff.mpr ⟨γ₀, smul_inv_smul γ₀ x', rfl⟩

/-- Definitional unfolding of the forward map of `adelicComponentFiberEquiv` as
`adelicFiberMap`. -/
theorem adelicComponentFiberEquiv_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (g : Gf) :
    (adelicComponentFiberEquiv ι X K g :
      MulAction.orbitRel.Quotient (adelicCongruenceSubgroup ι K g) X → _) =
      adelicFiberMap ι X K g := rfl

/-- Underlying quotient point of `adelicComponentFiberEquiv` evaluated on an orbit class
`Quotient.mk'' x`. -/
@[simp, grind =] theorem coe_adelicComponentFiberEquiv_mk (ι : Γ →* Gf) (X : Type*)
    [MulAction Γ X] (K : Subgroup Gf) (g : Gf) (x : X) :
    (adelicComponentFiberEquiv ι X K g (Quotient.mk'' x) : AdelicShimuraQuotient ι X K) =
      adelicShimuraMk ι X K (x, g) := rfl

/-- Dependent-sum decomposition $\mathrm{Sh}_K(\Gamma, X, \iota) \simeq \bigsqcup_q
\Gamma_{g_q}(\iota, K) \backslash X$ indexed by any double-coset representative section `rep`. -/
noncomputable def adelicShimuraQuotientEquivSigma (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (rep : DoubleCoset.Quotient (ι.range : Set Gf) K → Gf)
    (hrep : ∀ q, DoubleCoset.mk ι.range K (rep q) = q) :
    AdelicShimuraQuotient ι X K ≃
      Σ q : DoubleCoset.Quotient (ι.range : Set Gf) K,
        MulAction.orbitRel.Quotient (adelicCongruenceSubgroup ι K (rep q)) X :=
  (Equiv.sigmaFiberEquiv (adelicComponentMap ι X K)).symm.trans <|
    Equiv.sigmaCongrRight fun q ↦
      (Equiv.subtypeEquivRight fun z ↦ by rw [hrep q]).trans
        (adelicComponentFiberEquiv ι X K (rep q)).symm

/-- Definitional unfolding of `adelicShimuraQuotientEquivSigma`. -/
theorem adelicShimuraQuotientEquivSigma_def (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) (rep : DoubleCoset.Quotient (ι.range : Set Gf) K → Gf)
    (hrep : ∀ q, DoubleCoset.mk ι.range K (rep q) = q) :
    adelicShimuraQuotientEquivSigma ι X K rep hrep =
      ((Equiv.sigmaFiberEquiv (adelicComponentMap ι X K)).symm.trans <|
        Equiv.sigmaCongrRight fun q ↦
          (Equiv.subtypeEquivRight fun z ↦ by rw [hrep q]).trans
            (adelicComponentFiberEquiv ι X K (rep q)).symm) := rfl

/-- Evaluation of `(adelicShimuraQuotientEquivSigma ι X K rep hrep).symm` on a sigma orbit
representative `⟨q, Quotient.mk'' x⟩`. -/
@[grind =] theorem adelicShimuraQuotientEquivSigma_symm_mk (ι : Γ →* Gf) (X : Type*)
    [MulAction Γ X] (K : Subgroup Gf) (rep : DoubleCoset.Quotient (ι.range : Set Gf) K → Gf)
    (hrep : ∀ q, DoubleCoset.mk ι.range K (rep q) = q)
    (q : DoubleCoset.Quotient (ι.range : Set Gf) K) (x : X) :
    (adelicShimuraQuotientEquivSigma ι X K rep hrep).symm ⟨q, Quotient.mk'' x⟩ =
      adelicShimuraMk ι X K (x, rep q) := rfl

/-- Dependent-sum decomposition specialized to `Quotient.out` representatives on
$\iota(\Gamma) \backslash G_f / K$. -/
noncomputable def adelicShimuraQuotientEquivSigmaOut (ι : Γ →* Gf) (X : Type*) [MulAction Γ X]
    (K : Subgroup Gf) :
    AdelicShimuraQuotient ι X K ≃
      Σ q : DoubleCoset.Quotient (ι.range : Set Gf) K,
        MulAction.orbitRel.Quotient (adelicCongruenceSubgroup ι K q.out) X :=
  adelicShimuraQuotientEquivSigma ι X K Quotient.out Quotient.out_eq'
end AdelicQuotient
end TauCeti

/-! ### Borel neatness, principal congruence level N ≥ 3, and Jordan separation -/

namespace Matrix.GeneralLinearGroup

section BorelNeat
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The set $\mathrm{Eig}_{\mathbb{C}}(\gamma) \subseteq \mathbb{C}^\times$ of nonzero complex
roots of the characteristic polynomial of $\gamma \in \mathrm{GL}_I(\mathbb{Z})$. -/
def eigenvalueUnits (γ : GeneralLinearGroup I ℤ) : Set ℂˣ :=
  {u : ℂˣ | ((γ : Matrix I I ℤ).map (Int.castRingHom ℂ)).charpoly.IsRoot (u : ℂ)}

/-- Definitional unfolding of `eigenvalueUnits`. -/
theorem eigenvalueUnits_def (γ : GeneralLinearGroup I ℤ) :
    eigenvalueUnits γ =
      {u : ℂˣ | ((γ : Matrix I I ℤ).map (Int.castRingHom ℂ)).charpoly.IsRoot (u : ℂ)} := rfl

/-- Membership characterization of `eigenvalueUnits γ` as roots of the complex characteristic
polynomial of $\gamma$. -/
@[simp, grind =] theorem mem_eigenvalueUnits_iff {γ : GeneralLinearGroup I ℤ} {u : ℂˣ} :
    u ∈ eigenvalueUnits γ ↔
      ((γ : Matrix I I ℤ).map (Int.castRingHom ℂ)).charpoly.IsRoot (u : ℂ) := Iff.rfl

/-- Because $\gamma \in \mathrm{GL}_I(\mathbb{Z})$ is invertible, $0$ is never a root of the
characteristic polynomial of $\gamma_{\mathbb{C}}$. -/
theorem not_isRoot_charpoly_zero (γ : GeneralLinearGroup I ℤ) :
    ¬ ((γ : Matrix I I ℤ).map (Int.castRingHom ℂ)).charpoly.IsRoot 0 := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hunit : IsUnit ((γ : Matrix I I ℤ).map (Int.castRingHom ℂ)) :=
    (Units.map (RingHom.mapMatrix (m := I) (Int.castRingHom ℂ)).toMonoidHom γ).isUnit
  have hneg : IsUnit (Matrix.scalar I (0 : ℂ) - (γ : Matrix I I ℤ).map (Int.castRingHom ℂ)) := by
    simpa using hunit.neg
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hneg).ne_zero

/-- Finiteness of `eigenvalueUnits γ` for any $\gamma \in \mathrm{GL}_I(\mathbb{Z})$. -/
theorem finite_eigenvalueUnits (γ : GeneralLinearGroup I ℤ) : (eigenvalueUnits γ).Finite := by
  classical
  let p := ((γ : Matrix I I ℤ).map (Int.castRingHom ℂ)).charpoly
  have hp : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  refine Set.Finite.of_finite_image (f := ((↑) : ℂˣ → ℂ)) ?_ Units.val_injective.injOn
  refine p.roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hu

/-- Conjugation in $\mathrm{GL}_I(\mathbb{Z})$ preserves `eigenvalueUnits`. -/
@[simp] theorem eigenvalueUnits_conj (g γ : GeneralLinearGroup I ℤ) :
    eigenvalueUnits (g * γ * g⁻¹) = eigenvalueUnits γ := by
  ext u; simp only [mem_eigenvalueUnits_iff]
  let ψ := RingHom.mapMatrix (m := I) (Int.castRingHom ℂ)
  have hchar : (ψ (g * γ * g⁻¹ : GeneralLinearGroup I ℤ)).charpoly = (ψ γ).charpoly := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Matrix.charpoly_mul_comm, ← mul_assoc,
      ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  exact iff_of_eq (congrArg (fun p : ℂ[X] ↦ p.IsRoot (u : ℂ)) hchar)

/-- A unit $u \in \mathbb{C}^\times$ is an eigenvalue of $\gamma$ iff $u^{-1}$ is an eigenvalue of
$\gamma^{-1}$. -/
theorem inv_mem_eigenvalueUnits_inv {γ : GeneralLinearGroup I ℤ} {u : ℂˣ} :
    u⁻¹ ∈ eigenvalueUnits γ⁻¹ ↔ u ∈ eigenvalueUnits γ := by
  simp only [mem_eigenvalueUnits_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  let φ := (RingHom.mapMatrix (m := I) (Int.castRingHom ℂ)).toMonoidHom
  let γℂ : (Matrix I I ℂ)ˣ := Units.map φ γ
  have hγinv : ((γ⁻¹ : GeneralLinearGroup I ℤ) : Matrix I I ℤ).map (Int.castRingHom ℂ) =
      (γℂ⁻¹).val := by change (Units.map φ γ⁻¹).val = (γℂ⁻¹).val; rw [map_inv]
  have hid : Matrix.scalar I ((u⁻¹ : ℂˣ) : ℂ) - (γℂ⁻¹).val =
      -(Matrix.scalar I ((u⁻¹ : ℂˣ) : ℂ) * (Matrix.scalar I (u : ℂ) - γℂ.val) * (γℂ⁻¹).val) := by
    have hmul1 : Matrix.scalar I ((u⁻¹ : ℂˣ) : ℂ) * Matrix.scalar I (u : ℂ) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hmul2 : Matrix.scalar I ((u⁻¹ : ℂˣ) : ℂ) * γℂ.val * (γℂ⁻¹).val =
        Matrix.scalar I ((u⁻¹ : ℂˣ) : ℂ) := by rw [mul_assoc, Units.mul_inv, mul_one]
    rw [mul_sub, hmul1, sub_mul, one_mul, hmul2, neg_sub]
  rw [hγinv, hid, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul]
  have hu_det : (Matrix.scalar I ((u⁻¹ : ℂˣ) : ℂ)).det ≠ 0 := by
    simp [Matrix.scalar_apply, Matrix.det_diagonal]
  have hγ_det : (γℂ⁻¹).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp γℂ⁻¹.isUnit).ne_zero
  have hsign : (-1 : ℂ) ^ Fintype.card I ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [mul_eq_zero, hsign, hu_det, hγ_det, false_or, or_false]; rfl

/-- An element $\gamma \in \mathrm{GL}_I(\mathbb{Z})$ is *Borel neat* if the subgroup of
$\mathbb{C}^\times$ generated by `eigenvalueUnits γ` is torsion-free. -/
def IsBorelNeatElem (γ : GeneralLinearGroup I ℤ) : Prop :=
  IsMulTorsionFree (Subgroup.closure (eigenvalueUnits γ))

/-- Equivalence unfolding `IsBorelNeatElem γ` to torsion-freeness of the subgroup of
$\mathbb{C}^\times$ generated by `eigenvalueUnits γ`. -/
@[grind =] theorem isBorelNeatElem_iff {γ : GeneralLinearGroup I ℤ} :
    IsBorelNeatElem γ ↔ IsMulTorsionFree (Subgroup.closure (eigenvalueUnits γ)) := Iff.rfl

/-- A subgroup $\Lambda \le \mathrm{GL}_I(\mathbb{Z})$ is *Borel neat* if every $\gamma \in \Lambda$
is Borel neat. -/
def IsBorelNeat (Λ : Subgroup (GeneralLinearGroup I ℤ)) : Prop :=
  ∀ γ ∈ Λ, IsBorelNeatElem γ

/-- Equivalence unfolding `IsBorelNeat Λ` to elementwise Borel neatness on $\Lambda$. -/
@[grind =] theorem isBorelNeat_iff {Λ : Subgroup (GeneralLinearGroup I ℤ)} :
    IsBorelNeat Λ ↔ ∀ γ ∈ Λ, IsBorelNeatElem γ := Iff.rfl

/-- Downward hereditary closure of Borel neatness. -/
theorem IsBorelNeat.mono {Λ' Λ : Subgroup (GeneralLinearGroup I ℤ)} (h : Λ' ≤ Λ)
    (hΛ : IsBorelNeat Λ) : IsBorelNeat Λ' := fun γ hγ ↦ hΛ γ (h hγ)

/-- Conjugation invariance of Borel neatness on elements of $\mathrm{GL}_I(\mathbb{Z})$. -/
theorem IsBorelNeatElem.conj {γ : GeneralLinearGroup I ℤ} (hγ : IsBorelNeatElem γ)
    (g : GeneralLinearGroup I ℤ) : IsBorelNeatElem (g * γ * g⁻¹) := by
  rw [isBorelNeatElem_iff, eigenvalueUnits_conj]; exact hγ

/-- Conjugation invariance of Borel neatness on subgroups of $\mathrm{GL}_I(\mathbb{Z})$. -/
theorem IsBorelNeat.map_conj {Λ : Subgroup (GeneralLinearGroup I ℤ)} (hΛ : IsBorelNeat Λ)
    (g : GeneralLinearGroup I ℤ) : IsBorelNeat (Λ.map (MulAut.conj g).toMonoidHom) := by
  rintro _ ⟨γ, hγ, rfl⟩; exact (hΛ γ hγ).conj g

/-- Every Borel neat element of finite order in $\mathrm{GL}_I(\mathbb{Z})$ equals $1$. -/
theorem IsBorelNeatElem.eq_one_of_isOfFinOrder {γ : GeneralLinearGroup I ℤ}
    (hγ : IsBorelNeatElem γ) (hfin : IsOfFinOrder γ) : γ = 1 := by
  by_cases hI : IsEmpty I
  · have : Subsingleton (GeneralLinearGroup I ℤ) := inferInstance
    exact Subsingleton.elim γ 1
  rw [not_isEmpty_iff] at hI
  obtain ⟨m, hm0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let M : Matrix I I ℂ := (γ : Matrix I I ℤ).map (Int.castRingHom ℂ)
  have hMpow : M ^ m = 1 := by
    change ((RingHom.mapMatrix (m := I) (Int.castRingHom ℂ)) (γ : Matrix I I ℤ)) ^ m = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
  let q : ℂ[X] := minpoly ℂ M
  have hq_monic : q.Monic := minpoly.monic (Matrix.isIntegral M)
  have hq_char : q ∣ M.charpoly := Matrix.minpoly_dvd_charpoly M
  have hq_xm : q ∣ X ^ m - 1 :=
    minpoly.dvd ℂ M (by rw [map_sub, map_pow, aeval_X, map_one, hMpow, sub_self])
  have hroot_one : ∀ z : ℂ, q.IsRoot z → z = 1 := by
    intro z hz
    have hchar_z : M.charpoly.IsRoot z := by
      obtain ⟨r, hr⟩ := hq_char; rw [IsRoot.def, hr, eval_mul, hz.eq_zero, zero_mul]
    have hz0 : z ≠ 0 := fun h0 ↦ not_isRoot_charpoly_zero γ (h0 ▸ hchar_z)
    let u : ℂˣ := Units.mk0 z hz0
    have hu_mem : u ∈ eigenvalueUnits γ := hchar_z
    have hzm : z ^ m = 1 := by
      obtain ⟨r, hr⟩ := hq_xm
      have h0 : eval z (X ^ m - 1 : ℂ[X]) = 0 := by rw [hr, eval_mul, hz.eq_zero, zero_mul]
      simpa [sub_eq_zero] using h0
    have hum : (⟨u, Subgroup.subset_closure hu_mem⟩ : Subgroup.closure (eigenvalueUnits γ)) ^ m =
        1 := Subtype.ext (Units.ext hzm)
    have : IsMulTorsionFree (Subgroup.closure (eigenvalueUnits γ)) := hγ
    have hu1 :
        (⟨u, Subgroup.subset_closure hu_mem⟩ : Subgroup.closure (eigenvalueUnits γ)) = 1 := by
      by_contra hne
      exact not_isOfFinOrder_of_isMulTorsionFree hne
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm0, hum⟩)
    exact congrArg (fun x : Subgroup.closure (eigenvalueUnits γ) ↦ ((x : ℂˣ) : ℂ)) hu1
  obtain ⟨z₀, hz₀⟩ :=
    IsAlgClosed.exists_root q (ne_of_gt (minpoly.degree_pos (Matrix.isIntegral M)))
  obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr (hroot_one z₀ hz₀ ▸ hz₀)
  rw [C_1] at hq₁
  have hq₁_monic : q₁.Monic := (monic_X_sub_C (1 : ℂ)).of_mul_monic_left (hq₁ ▸ hq_monic)
  have hq₁_dvd : q₁ ∣ ∑ i ∈ Finset.range m, (X : ℂ[X]) ^ i := by
    have hxm_geom : (X ^ m - 1 : ℂ[X]) = (X - 1) * ∑ i ∈ Finset.range m, X ^ i := by
      rw [mul_comm, geom_sum_mul]
    have hd : (X - 1 : ℂ[X]) * q₁ ∣ (X - 1) * ∑ i ∈ Finset.range m, X ^ i := by
      rwa [← hq₁, ← hxm_geom]
    exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero (1 : ℂ))).mp hd
  have hq₁_one : q₁ = 1 := by
    by_contra hne1
    have hdeg_ne : q₁.degree ≠ 0 := fun hd0 ↦
      hne1 (Polynomial.eq_one_of_monic_natDegree_zero hq₁_monic
        (natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le))
    obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_root q₁ hdeg_ne
    have hz₁_eq : z₁ = 1 :=
      hroot_one z₁ (by rw [IsRoot.def, hq₁, eval_mul, hz₁.eq_zero, mul_zero])
    obtain ⟨s, hs⟩ := hq₁_dvd
    have heval : eval (1 : ℂ) (∑ i ∈ Finset.range m, (X : ℂ[X]) ^ i) = 0 := by
      rw [hs, eval_mul, ← hz₁_eq, hz₁.eq_zero, zero_mul]
    rw [← Polynomial.coe_evalRingHom, map_sum] at heval
    simp only [Polynomial.coe_evalRingHom, eval_pow, eval_X, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at heval
    omega
  have hM1 : M = 1 := by
    have haeval : aeval M q = 0 := minpoly.aeval ℂ M
    rwa [hq₁, hq₁_one, mul_one, map_sub, aeval_X, map_one (aeval M), sub_eq_zero] at haeval
  ext i j
  have hij_eq := congrFun (congrFun hM1 i) j
  by_cases hij : i = j <;> simpa [M, hij, Matrix.one_apply] using hij_eq

/-- Every Borel neat subgroup of $\mathrm{GL}_I(\mathbb{Z})$ is torsion-free. -/
theorem IsBorelNeat.isMulTorsionFree {Λ : Subgroup (GeneralLinearGroup I ℤ)}
    (hΛ : IsBorelNeat Λ) : IsMulTorsionFree Λ := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ hg1 <| Subtype.ext ?_
  exact (hΛ g.1 g.2).eq_one_of_isOfFinOrder (Λ.subtype.isOfFinOrder hfin)

/-- If $f : G \to \mathrm{GL}_I(\mathbb{Z})$ is injective, $f(\Lambda)$ is Borel neat, and $G$ acts
on $Y$ with finite stabilizer at $y$, then no nontrivial element of $\Lambda$ fixes $y$. -/
theorem IsBorelNeat.eq_one_of_smul_eq_self_of_finite_stabilizer
    {G Y : Type*} [Group G] [MulAction G Y] {f : G →* GeneralLinearGroup I ℤ}
    (hf : Function.Injective f) {Λ : Subgroup G} (hΛ : IsBorelNeat (Λ.map f))
    {y : Y} [Finite (MulAction.stabilizer G y)] {g : G} (hg : g ∈ Λ) (hgy : g • y = y) :
    g = 1 := by
  let gs : MulAction.stabilizer G y := ⟨g, hgy⟩
  have hfin_g : IsOfFinOrder g :=
    (MulAction.stabilizer G y).subtype.isOfFinOrder (isOfFinOrder_of_finite gs)
  have hf1 : f g = 1 :=
    (hΛ (f g) (Subgroup.mem_map_of_mem f hg)).eq_one_of_isOfFinOrder (f.isOfFinOrder hfin_g)
  exact hf (hf1.trans (map_one f).symm)

/-- Point-stabilizer triviality formulation of free action for subgroups mapping injectively into a
Borel neat subgroup of $\mathrm{GL}_I(\mathbb{Z})$. -/
theorem IsBorelNeat.stabilizer_eq_bot_of_finite_stabilizer
    {G Y : Type*} [Group G] [MulAction G Y] {f : G →* GeneralLinearGroup I ℤ}
    (hf : Function.Injective f) {Λ : Subgroup G} (hΛ : IsBorelNeat (Λ.map f))
    (y : Y) [Finite (MulAction.stabilizer G y)] :
    MulAction.stabilizer Λ y = ⊥ := by
  rw [eq_bot_iff]; intro g hgy; rw [Subgroup.mem_bot]
  exact Subtype.ext (IsBorelNeat.eq_one_of_smul_eq_self_of_finite_stabilizer hf hΛ g.2 hgy)

private lemma isIntegral_eigenvalue_div_of_mem_principalCongruence
    {N : ℕ} (hN : N ≠ 0) {γ : GeneralLinearGroup I ℤ}
    (hγ : γ ∈ principalCongruenceSubgroupZMod I N) {u : ℂˣ} (hu : u ∈ eigenvalueUnits γ) :
    IsIntegral ℤ (((u : ℂ) - 1) / (N : ℂ)) := by
  let B : Matrix I I ℤ := fun i j ↦ ((γ : Matrix I I ℤ) i j - (1 : Matrix I I ℤ) i j) / (N : ℤ)
  have hB : (γ : Matrix I I ℤ) = 1 + (N : ℤ) • B := by
    ext i j
    have hmul : (N : ℤ) * B i j = (γ : Matrix I I ℤ) i j - (1 : Matrix I I ℤ) i j :=
      Int.mul_ediv_cancel' (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hγ i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul, add_sub_cancel]
  let t : ℂ := ((u : ℂ) - 1) / (N : ℂ)
  have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hut : (u : ℂ) = 1 + (N : ℂ) * t := by rw [mul_div_cancel₀ _ hNℂ, add_sub_cancel]
  let Bℂ : Matrix I I ℂ := B.map (Int.castRingHom ℂ)
  have hγℂ : (γ : Matrix I I ℤ).map (Int.castRingHom ℂ) = 1 + (N : ℂ) • Bℂ := by
    ext i j
    simp only [hB, Bℂ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hscal : Matrix.scalar I (u : ℂ) - (γ : Matrix I I ℤ).map (Int.castRingHom ℂ) =
      (N : ℂ) • (Matrix.scalar I t - Bℂ) := by
    rw [hγℂ, hut]; ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, sub_eq_add_neg, mul_add]; ring
  have hdet0 : (Matrix.scalar I (u : ℂ) - (γ : Matrix I I ℤ).map (Int.castRingHom ℂ)).det = 0 := by
    simpa [Polynomial.IsRoot.def, Matrix.eval_charpoly] using hu
  rw [hscal, Matrix.det_smul] at hdet0
  have hBdet : (Matrix.scalar I t - Bℂ).det = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left (pow_ne_zero _ hNℂ)
  refine ⟨B.charpoly, Matrix.charpoly_monic B, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map B (algebraMap ℤ ℂ), Matrix.eval_charpoly]
  exact hBdet

/-- **Borel's congruence neatness theorem**: for every integer $N \ge 3$, the principal congruence
subgroup $\Gamma_I(N) = \ker(\mathrm{GL}_I(\mathbb{Z}) \to \mathrm{GL}_I(\mathbb{Z}/N\mathbb{Z}))$
is Borel neat. -/
theorem isBorelNeat_principalCongruenceSubgroupZMod {N : ℕ} (hN : 3 ≤ N) :
    IsBorelNeat (principalCongruenceSubgroupZMod I N) := by
  intro γ hγ; rw [isBorelNeatElem_iff]
  have hN0 : N ≠ 0 := by omega
  have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  obtain ⟨p, k, hp, hpk3, hpkN⟩ : ∃ p k : ℕ, p.Prime ∧ 3 ≤ p ^ k ∧ p ^ k ∣ N := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt (by omega : 2 < N) with
      h4 | ⟨q, hq, hqN, hq_odd⟩
    · exact ⟨2, 2, Nat.prime_two, by decide, h4⟩
    · have hq3 : 3 ≤ q := by
        have hq2 := hq.two_le
        have hne2 : q ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ even_two)
        omega
      exact ⟨q, 1, hq, by simpa using hq3, by simpa using hqN⟩
  let fpos : ℂˣ → ℂ := fun u ↦ ((u : ℂ) - 1) / (N : ℂ)
  let fneg : ℂˣ → ℂ := fun u ↦ (((u⁻¹ : ℂˣ) : ℂ) - 1) / (N : ℂ)
  let S₀ : Set ℂ := fpos '' eigenvalueUnits γ ∪ fneg '' eigenvalueUnits γ
  have hS₀_fin : S₀.Finite :=
    ((finite_eigenvalueUnits γ).image fpos).union ((finite_eigenvalueUnits γ).image fneg)
  have hγ_inv : γ⁻¹ ∈ principalCongruenceSubgroupZMod I N :=
    (principalCongruenceSubgroupZMod I N).inv_mem hγ
  have hS₀_int : ∀ x ∈ S₀, IsIntegral ℤ x := by
    rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact isIntegral_eigenvalue_div_of_mem_principalCongruence hN0 hγ hu
    · exact isIntegral_eigenvalue_div_of_mem_principalCongruence hN0 hγ_inv
        (inv_mem_eigenvalueUnits_inv.mpr hu)
  let A : Subalgebra ℤ ℂ := Algebra.adjoin ℤ S₀
  have : Module.Finite ℤ A := Module.Finite.of_fg (fg_adjoin_of_finite hS₀_fin hS₀_int)
  have : Module.IsTorsionFree ℤ A :=
    Function.Injective.moduleIsTorsionFree A.val Subtype.val_injective (fun _ _ ↦ rfl)
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  have hreg : IsLeftRegular (p : A) := fun x y hxy ↦ Subtype.ext <|
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
      (by simpa using congrArg Subtype.val hxy)
  have hsep : ∀ x : A, (∀ j, (p : A) ^ j ∣ x) → x = 0 := by
    intro x hx
    let b := Module.Free.chooseBasis ℤ A
    refine b.ext_elem fun idx ↦ ?_
    rw [map_zero, Finsupp.zero_apply]; by_contra hne
    let m : ℤ := b.repr x idx
    obtain ⟨c, hc⟩ := hx (m.natAbs + 1)
    have hsmul : (p : A) ^ (m.natAbs + 1) * c = (((p ^ (m.natAbs + 1) : ℕ) : ℤ)) • c := by
      ext; simp [zsmul_eq_mul]
    have hm_eq : m = ((p ^ (m.natAbs + 1) : ℕ) : ℤ) * b.repr c idx := by
      change b.repr x idx = _; rw [hc, hsmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    have hdvd : p ^ (m.natAbs + 1) ∣ m.natAbs := by
      refine ⟨(b.repr c idx).natAbs, ?_⟩
      have h := congrArg Int.natAbs hm_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hlt : m.natAbs < p ^ (m.natAbs + 1) := lt_of_lt_of_le
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.pow_le_pow_left hp.two_le _)
    exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd)
  let Hcong : Subgroup ℂˣ :=
    { carrier := {u : ℂˣ | (∃ a : A, (a : ℂ) = (u : ℂ) ∧ (p : A) ^ k ∣ a - 1) ∧
        (∃ a' : A, (a' : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) ∧ (p : A) ^ k ∣ a' - 1)}
      one_mem' := ⟨⟨1, rfl, by simp⟩, ⟨1, by simp, by simp⟩⟩
      inv_mem' := fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa using h1⟩
      mul_mem' := by
        rintro u₁ u₂ ⟨⟨a₁, ha₁, d₁, hd₁⟩, ⟨a₁', ha₁', d₁', hd₁'⟩⟩
          ⟨⟨a₂, ha₂, d₂, hd₂⟩, ⟨a₂', ha₂', d₂', hd₂'⟩⟩
        refine ⟨⟨a₁ * a₂, by simp [ha₁, ha₂], d₁ * a₂ + d₂, ?_⟩,
          ⟨a₂' * a₁', by simp [ha₁', ha₂'], d₂' * a₁' + d₁', ?_⟩⟩
        · rw [show a₁ * a₂ - 1 = (a₁ - 1) * a₂ + (a₂ - 1) by ring, hd₁, hd₂]; ring
        · rw [show a₂' * a₁' - 1 = (a₂' - 1) * a₁' + (a₁' - 1) by ring, hd₂', hd₁']; ring }
  have hle : Subgroup.closure (eigenvalueUnits γ) ≤ Hcong := by
    rw [Subgroup.closure_le]; intro u hu
    obtain ⟨r, rfl⟩ := hpkN
    let β : A := ⟨fpos u, Algebra.subset_adjoin (Or.inl ⟨u, hu, rfl⟩)⟩
    let β' : A := ⟨fneg u, Algebra.subset_adjoin (Or.inr ⟨u, hu, rfl⟩)⟩
    refine ⟨⟨1 + ((p ^ k * r : ℕ) : A) * β, ?_, (r : A) * β, by push_cast; ring⟩,
      ⟨1 + ((p ^ k * r : ℕ) : A) * β', ?_, (r : A) * β', by push_cast; ring⟩⟩
    · change (1 : ℂ) + ((p ^ k * r : ℕ) : ℂ) * (((u : ℂ) - 1) / ((p ^ k * r : ℕ) : ℂ)) = u
      rw [mul_div_cancel₀ _ hNℂ, add_sub_cancel]
    · change (1 : ℂ) + ((p ^ k * r : ℕ) : ℂ) * ((((u⁻¹ : ℂˣ) : ℂ) - 1) / ((p ^ k * r : ℕ) : ℂ)) =
        (u⁻¹ : ℂˣ)
      rw [mul_div_cancel₀ _ hNℂ, add_sub_cancel]
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun ζ hζ1 hfin ↦ hζ1 <| Subtype.ext <|
    Units.ext ?_
  obtain ⟨⟨a, ha_coe, ha_dvd⟩, -⟩ := hle ζ.2
  obtain ⟨m, hm0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have ha_pow : a ^ m = 1 := Subtype.ext <| by
    have hζpow : (ζ.1 : ℂ) ^ m = 1 := by
      simpa using congrArg (fun x : Subgroup.closure (eigenvalueUnits γ) ↦ ((x : ℂˣ) : ℂ)) hpow
    simpa [ha_coe] using hζpow
  have ha1 : a = 1 := TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp hreg hsep hpk3
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm0, ha_pow⟩) ha_dvd
  simpa [ha1] using ha_coe.symm

/-- Sharpness at $N = 2$: when $I$ is nonempty, $\Gamma_I(2)$ is not Borel neat. -/
theorem not_isBorelNeat_principalCongruenceSubgroupZMod_two [Nonempty I] :
    ¬ IsBorelNeat (principalCongruenceSubgroupZMod I 2) := fun h ↦
  not_isMulTorsionFree_principalCongruenceSubgroupZMod_two h.isMulTorsionFree
end BorelNeat

section FinTwoSeparation

/-- Sharpness at $N = 2$ on $I = \mathrm{Fin}\ 2$: $\Gamma_{\mathrm{Fin}\ 2}(2)$ is not Borel
neat. -/
theorem not_isBorelNeat_principalCongruenceSubgroupZMod_fin_two_two :
    ¬ IsBorelNeat (principalCongruenceSubgroupZMod (Fin 2) 2) :=
  not_isBorelNeat_principalCongruenceSubgroupZMod_two

/-- The Jordan negative-unipotent matrix $M = \begin{pmatrix} -1 & 1 \\ 0 & -1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$. -/
def jordanNegUnipotent : GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of ![![(-1 : ℤ), 1], ![0, -1]]
  inv := Matrix.of ![![(-1 : ℤ), -1], ![0, -1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix entries of `jordanNegUnipotent`. -/
theorem jordanNegUnipotent_def :
    (jordanNegUnipotent : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(-1 : ℤ), 1], ![0, -1]] := rfl

private lemma jordanNegUnipotent_pow_entries (n : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) ℤ := (jordanNegUnipotent ^ n : GeneralLinearGroup (Fin 2) ℤ)
    M 0 0 = (-1 : ℤ) ^ n ∧ M 1 0 = 0 ∧ M 1 1 = (-1 : ℤ) ^ n ∧
      M 0 1 = (-1 : ℤ) ^ (n + 1) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h00, h10, h11, h01⟩ := ih
    simp only [pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [h00, h10, h11, h01, jordanNegUnipotent_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Nat.cast_add, Nat.cast_one]
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- Every positive natural power of `jordanNegUnipotent` is nontrivial. -/
theorem pow_jordanNegUnipotent_ne_one {n : ℕ} (hn : 0 < n) : jordanNegUnipotent ^ n ≠ 1 := by
  intro h
  have h01 := (jordanNegUnipotent_pow_entries n).2.2.2
  rw [h] at h01
  rcases mul_eq_zero.mp h01.symm with hsign | hn0
  · exact pow_ne_zero (n + 1) (by decide : (-1 : ℤ) ≠ 0) hsign
  · omega

/-- The cyclic subgroup generated by `jordanNegUnipotent` is torsion-free. -/
theorem isMulTorsionFree_zpowers_jordanNegUnipotent :
    IsMulTorsionFree (Subgroup.zpowers jordanNegUnipotent) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ ?_
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
  have hk0 : k ≠ 0 := by rintro rfl; apply hg1; apply Subtype.ext; simpa using hk.symm
  obtain ⟨m, hm0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hkm : jordanNegUnipotent ^ (k * (m : ℤ)) = 1 := by
    rw [_root_.zpow_mul, zpow_natCast, hk]; exact congrArg Subtype.val hpow
  have hnat : jordanNegUnipotent ^ (k.natAbs * m) = 1 := by
    rcases le_or_gt 0 k with hkpos | hkneg
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hkpos
      simpa [← zpow_natCast, Nat.cast_mul, habs] using hkm
    · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hkneg.le
      have hinv := inv_eq_one.mpr hkm
      simpa [← zpow_natCast, Nat.cast_mul, habs, ← zpow_neg, neg_mul] using hinv
  exact pow_jordanNegUnipotent_ne_one (Nat.mul_pos (Int.natAbs_pos.mpr hk0) hm0) hnat

/-- The cyclic subgroup generated by `jordanNegUnipotent` is infinite. -/
theorem infinite_zpowers_jordanNegUnipotent :
    Infinite (Subgroup.zpowers jordanNegUnipotent) := by
  rw [← not_finite_iff_infinite]; intro hfin
  have hord : IsOfFinOrder (⟨jordanNegUnipotent, Subgroup.mem_zpowers _⟩ :
      Subgroup.zpowers jordanNegUnipotent) := isOfFinOrder_of_finite _
  obtain ⟨m, hm0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
  exact pow_jordanNegUnipotent_ne_one hm0 (by simpa using congrArg Subtype.val hpow)

/-- `jordanNegUnipotent` is not Borel neat (since $-1 \in \mathrm{Eig}_{\mathbb{C}}(M)$ has order
$2$). -/
theorem not_isBorelNeatElem_jordanNegUnipotent : ¬ IsBorelNeatElem jordanNegUnipotent := by
  rw [isBorelNeatElem_iff]; intro htf
  have : IsMulTorsionFree (Subgroup.closure (eigenvalueUnits jordanNegUnipotent)) := htf
  have hmem : (-1 : ℂˣ) ∈ eigenvalueUnits jordanNegUnipotent := by
    rw [mem_eigenvalueUnits_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [jordanNegUnipotent_def]
  let ζ : Subgroup.closure (eigenvalueUnits jordanNegUnipotent) :=
    ⟨-1, Subgroup.subset_closure hmem⟩
  have hζ_ne : ζ ≠ 1 := fun h ↦ by
    have h1 : (-1 : ℂ) = 1 :=
      congrArg (fun x : Subgroup.closure (eigenvalueUnits jordanNegUnipotent) ↦ ((x : ℂˣ) : ℂ)) h
    norm_num at h1
  have hζ_sq : ζ ^ 2 = 1 := Subtype.ext <| Units.ext <| by
    change ((-1 : ℂ) ^ 2) = 1; norm_num
  exact not_isOfFinOrder_of_isMulTorsionFree hζ_ne
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hζ_sq⟩)

/-- Strict separation from torsion-freeness: $\langle M \rangle \le \mathrm{GL}_2(\mathbb{Z})$ is
torsion-free and infinite, yet is not Borel neat. -/
theorem not_isBorelNeat_zpowers_jordanNegUnipotent :
    ¬ IsBorelNeat (Subgroup.zpowers jordanNegUnipotent) := fun h ↦
  not_isBorelNeatElem_jordanNegUnipotent (h jordanNegUnipotent (Subgroup.mem_zpowers _))
end FinTwoSeparation
end Matrix.GeneralLinearGroup

end
