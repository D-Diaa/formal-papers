module

public import PaperLib.Topology.Homotopy.OrbitCategory
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic

/-!
# Dress–Green Mackey Functors, Double-Coset Decomposition, and Orbit-Category Bridges

Dress–Green Mackey functors `AlgebraicTopology.MackeyFunctor R G` for a finite group `G` over a
semiring `R` without `Eq.rec` casts, with Weyl-group actions, representative-independent Mackey
formulas, Bredon orbit-category bridges, Higman–Maschke splittings, and canonical examples.

## Main declarations

- `AlgebraicTopology.MackeyFunctor`, `MackeyFunctor.Hom`, `MackeyFunctor.prod`,
  `MackeyFunctor.IsCohomological`: Dress–Green Mackey functors, morphisms, category, direct sums.
- `MackeyFunctor.conjEquiv`, `MackeyFunctor.weylRepresentation`, `MackeyFunctor.mackeySummand`:
  Weyl-group actions and representative-independent double-coset Mackey sums.
- `MackeyFunctor.toContravariantOrbitFunctor`, `MackeyFunctor.toCovariantOrbitFunctor`,
  `MackeyFunctor.transferSection`: `MulAction.OrbitCat G` bridges and Higman–Maschke splittings.
- `Representation.fixedPointMackeyFunctor`, `MackeyFunctor.const`, `MackeyFunctor.topSkyscraper`:
  fixed-point, constant, and top-skyscraper Mackey functors and `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe v u w

namespace AlgebraicTopology

section SubgroupHelpers
variable {G : Type u} [Group G]
private lemma map_toMonoidHom_conj_eq_smul (s : G) (H : Subgroup G) :
    H.map (MulAut.conj s).toMonoidHom = MulAut.conj s • H := rfl

/-- Conjugating `H ⊓ s⁻¹ K s` by `s` yields `K ⊓ s H s⁻¹`. -/
lemma map_conj_inf_map_conj_inv_eq (H K : Subgroup G) (s : G) :
    (H ⊓ K.map (MulAut.conj s⁻¹).toMonoidHom).map (MulAut.conj s).toMonoidHom =
      K ⊓ H.map (MulAut.conj s).toMonoidHom := by
  rw [map_toMonoidHom_conj_eq_smul, map_toMonoidHom_conj_eq_smul, map_toMonoidHom_conj_eq_smul,
    Subgroup.smul_inf]; ext x; simp [TauCeti.mem_conj_smul, mul_assoc, and_comm]

/-- Conjugating a subgroup `H` by `1 : G` returns `H`. -/
lemma map_conj_one_eq (H : Subgroup G) : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by ext; simp

private lemma map_conj_mul_eq {H K L : Subgroup G} {g₁ g₂ : G}
    (h₁ : H.map (MulAut.conj g₁).toMonoidHom = K) (h₂ : K.map (MulAut.conj g₂).toMonoidHom = L) :
    H.map (MulAut.conj (g₂ * g₁)).toMonoidHom = L := by
  rw [← h₂, ← h₁, Subgroup.map_map]; ext x; simp [MulAut.conj_apply, mul_assoc]

private lemma map_conj_eq_self_of_mem {H : Subgroup G} {h : G} (hh : h ∈ H) :
    H.map (MulAut.conj h).toMonoidHom = H := Subgroup.conj_smul_eq_self_of_mem hh

/-- If `g H g⁻¹ = K`, then `g⁻¹ K g = H`. -/
lemma map_conj_inv_eq_of_map_conj_eq {H K : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom = K) : K.map (MulAut.conj g⁻¹).toMonoidHom = H := by
  ext x; simp [← h, MulAut.conj_apply, mul_assoc]

private lemma map_conj_mackey_cod {H K : Subgroup G} {s₁ k h : G} (hk : k ∈ K) (hh : h ∈ H) :
    (K ⊓ H.map (MulAut.conj s₁).toMonoidHom).map (MulAut.conj k).toMonoidHom =
      K ⊓ H.map (MulAut.conj (k * s₁ * h)).toMonoidHom := by
  rw [map_toMonoidHom_conj_eq_smul, map_toMonoidHom_conj_eq_smul, map_toMonoidHom_conj_eq_smul,
    ← TauCeti.mackeySubgroup_def, ← TauCeti.mackeySubgroup_def]
  exact (TauCeti.mackeySubgroup_conj hk hh).symm

private lemma map_conj_inv_mackey_dom {H K : Subgroup G} {s₁ k h : G} (hk : k ∈ K) (hh : h ∈ H) :
    (H ⊓ K.map (MulAut.conj s₁⁻¹).toMonoidHom).map (MulAut.conj h⁻¹).toMonoidHom =
      H ⊓ K.map (MulAut.conj (k * s₁ * h)⁻¹).toMonoidHom :=
  (show (k * s₁ * h)⁻¹ = h⁻¹ * s₁⁻¹ * k⁻¹ by simp [mul_inv_rev, mul_assoc]) ▸
    map_conj_mackey_cod (H.inv_mem hh) (K.inv_mem hk)

private lemma mackeySubgroup_subgroupOf_eq {H K L : Subgroup G} (s : L) :
    TauCeti.mackeySubgroup s (H.subgroupOf L) (K.subgroupOf L) =
      (K ⊓ H.map (MulAut.conj (s : G)).toMonoidHom).subgroupOf L := by
  ext x; simp only [TauCeti.mem_mackeySubgroup_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨hxK, hxH⟩ ↦ ⟨hxK, (s : G)⁻¹ * (x : G) * (s : G), by simpa using hxH,
    by simp [mul_assoc]⟩, fun ⟨hxK, y, hyH, hyx⟩ ↦ ⟨hxK, ?_⟩⟩
  convert hyH using 1; simp [← hyx, mul_assoc]

/-- If an orbit-category morphism `f : H ⟶ K` sends `1 · H` to `g K`, then `H ≤ g K g⁻¹`. -/
lemma orbit_apply_one_subconj {H K : MulAction.OrbitCat G} (f : H ⟶ K) {g : G}
    (hf : f ((1 : G) : G ⧸ H.subgroup) = (g : G ⧸ K.subgroup)) :
    H.subgroup ≤ K.subgroup.map (MulAut.conj g).toMonoidHom :=
  le_trans (fun x hx ↦ Subgroup.mem_map.mpr ⟨g⁻¹ * x * g, Subgroup.mem_map.mpr ⟨x, hx, by simp⟩,
    by simp [mul_assoc]⟩) (Subgroup.map_mono <|
      (MulAction.mem_fixedPoints_quotient_iff H.subgroup K.subgroup g).mp
        (hf ▸ MulAction.OrbitCat.apply_one_mem_fixedPoints f))

private lemma orbit_subconj_eq {H K : MulAction.OrbitCat G} (f : H ⟶ K) {g : G}
    (hf : f ((1 : G) : G ⧸ H.subgroup) = (g : G ⧸ K.subgroup)) :
    K.subgroup.map (MulAut.conj (f ((1 : G) : G ⧸ H.subgroup)).out).toMonoidHom =
      K.subgroup.map (MulAut.conj g).toMonoidHom := by
  set g₁ := (f ((1 : G) : G ⧸ H.subgroup)).out
  have hk : g₁⁻¹ * g ∈ K.subgroup := QuotientGroup.eq.mp ((QuotientGroup.out_eq' _).trans hf)
  exact (mul_inv_cancel_left g₁ g).symm ▸ (map_conj_mul_eq (map_conj_eq_self_of_mem hk) rfl).symm

private lemma orbit_comp_apply_one {H K L : MulAction.OrbitCat G} (f₁ : H ⟶ K) (f₂ : K ⟶ L)
    {g₁ g₂ : G} (hf₁ : f₁ ((1 : G) : G ⧸ H.subgroup) = (g₁ : G ⧸ K.subgroup))
    (hf₂ : f₂ ((1 : G) : G ⧸ K.subgroup) = (g₂ : G ⧸ L.subgroup)) :
    (f₁ ≫ f₂) ((1 : G) : G ⧸ H.subgroup) = ((g₁ * g₂ : G) : G ⧸ L.subgroup) := by
  have h1 : (g₁ : G ⧸ K.subgroup) = g₁ • ((1 : G) : G ⧸ K.subgroup) := by
    change (g₁ : G ⧸ K.subgroup) = ((g₁ * 1 : G) : G ⧸ K.subgroup); rw [mul_one]
  rw [MulAction.OrbitCat.comp_apply, hf₁, h1, map_smul, hf₂]; rfl

/-- If `K ≤ H` is normal as a subgroup of `H`, every `x ∈ H` normalizes `K` in `G`. -/
lemma map_conj_eq_of_normal_subgroupOf {K H : Subgroup G} (h : K ≤ H)
    [hN : (K.subgroupOf H).Normal] {x : G} (hx : x ∈ H) :
    K.map (MulAut.conj x).toMonoidHom = K := by
  ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨k, hkK, hk⟩ ↦ hk ▸ Subgroup.mem_subgroupOf.mp
    (hN.conj_mem ⟨k, h hkK⟩ hkK ⟨x, hx⟩), fun hyK ↦ ⟨x⁻¹ * y * x, ?_, by simp [mul_assoc]⟩⟩
  simpa using Subgroup.mem_subgroupOf.mp (hN.conj_mem ⟨y, h hyK⟩ hyK (⟨x, hx⟩⁻¹ : H))
end SubgroupHelpers

/-- A Dress–Green Mackey functor for a finite group `G` over a semiring `R`, assigning `R`-modules
`obj H` with restriction, transfer, and conjugation maps satisfying the Mackey axioms. -/
structure MackeyFunctor (R : Type v) [Semiring R] (G : Type u) [Group G] [Finite G] where
  /-- Underlying `R`-module `M(H)` assigned to a subgroup `H ≤ G`. -/
  obj : Subgroup G → Type w
  /-- Additive commutative monoid structure on each value `M(H)`. -/
  [addCommMonoid : ∀ H, AddCommMonoid (obj H)]
  /-- Left `R`-module structure on each value `M(H)`. -/
  [module : ∀ H, Module R (obj H)]
  /-- Contravariant restriction `R`-linear map `M(H) →ₗ[R] M(K)` for `K ≤ H`. -/
  res {K H : Subgroup G} : K ≤ H → (obj H →ₗ[R] obj K)
  /-- Covariant transfer (induction) `R`-linear map `M(K) →ₗ[R] M(H)` for `K ≤ H`. -/
  tr {K H : Subgroup G} : K ≤ H → (obj K →ₗ[R] obj H)
  /-- Conjugation `R`-linear map `M(H) →ₗ[R] M(K)` whenever `g H g⁻¹ = K`. -/
  conj {H K : Subgroup G} (g : G) : H.map (MulAut.conj g).toMonoidHom = K → (obj H →ₗ[R] obj K)
  /-- Restriction along `H ≤ H` is the identity map. -/
  res_refl (H : Subgroup G) : res (le_rfl : H ≤ H) = LinearMap.id
  /-- Contravariant functoriality of restriction along `J ≤ K ≤ H`. -/
  res_comp {J K H : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) :
    (res h₁).comp (res h₂) = res (h₁.trans h₂)
  /-- Transfer along `H ≤ H` is the identity map. -/
  tr_refl (H : Subgroup G) : tr (le_rfl : H ≤ H) = LinearMap.id
  /-- Covariant functoriality of transfer along `J ≤ K ≤ H`. -/
  tr_comp {J K H : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) : (tr h₂).comp (tr h₁) = tr (h₁.trans h₂)
  /-- Conjugation by `1 : G` is the identity map. -/
  conj_one (H : Subgroup G) (h : H.map (MulAut.conj 1).toMonoidHom = H) : conj 1 h = LinearMap.id
  /-- Multiplicativity of conjugation along `g₁` and `g₂`. -/
  conj_mul {H K L : Subgroup G} (g₁ g₂ : G) (h₁ : H.map (MulAut.conj g₁).toMonoidHom = K)
    (h₂ : K.map (MulAut.conj g₂).toMonoidHom = L)
    (h : H.map (MulAut.conj (g₂ * g₁)).toMonoidHom = L) :
    (conj g₂ h₂).comp (conj g₁ h₁) = conj (g₂ * g₁) h
  /-- Inner-conjugation triviality: elements `h ∈ H` act as the identity on `M(H)`. -/
  conj_mem {H : Subgroup G} {h : G} :
    h ∈ H → ∀ e : H.map (MulAut.conj h).toMonoidHom = H, conj h e = LinearMap.id
  /-- Equivariance of restriction under subgroup conjugation. -/
  conj_res {K H K' H' : Subgroup G} (g : G) (hKH : K ≤ H)
    (hK : K.map (MulAut.conj g).toMonoidHom = K') (hH : H.map (MulAut.conj g).toMonoidHom = H')
    (hK'H' : K' ≤ H') : (conj g hK).comp (res hKH) = (res hK'H').comp (conj g hH)
  /-- Equivariance of transfer under subgroup conjugation. -/
  conj_tr {K H K' H' : Subgroup G} (g : G) (hKH : K ≤ H)
    (hK : K.map (MulAut.conj g).toMonoidHom = K') (hH : H.map (MulAut.conj g).toMonoidHom = H')
    (hK'H' : K' ≤ H') : (conj g hH).comp (tr hKH) = (tr hK'H').comp (conj g hK)
  /-- Double-coset Mackey decomposition formula for `res hKL ∘ tr hHL` across `K \ L / H`. -/
  mackey {H K L : Subgroup G} (hHL : H ≤ L) (hKL : K ≤ L) : (res hKL).comp (tr hHL) =
    ∑ᶠ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
      (tr (inf_le_left : K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom ≤ K)).comp
        ((conj ((Quotient.out D : L) : G) (map_conj_inf_map_conj_inv_eq H K _)).comp
          (res (inf_le_left :
            H ⊓ K.map (MulAut.conj ((Quotient.out D : L) : G)⁻¹).toMonoidHom ≤ H)))

attribute [instance] MackeyFunctor.addCommMonoid MackeyFunctor.module

namespace MackeyFunctor

section Semiring
variable {R : Type v} [Semiring R] {G : Type u} [Group G] [Finite G]

section Methods
variable (M : MackeyFunctor.{v, u, w} R G)
/-- Canonical conjugation `R`-linear map `M(H) →ₗ[R] M(g H g⁻¹)`. -/
def conjSubgroup (g : G) (H : Subgroup G) :
    M.obj H →ₗ[R] M.obj (H.map (MulAut.conj g : G →* G)) := M.conj g rfl

/-- Definitional formula for `conjSubgroup g H` as `M.conj g rfl`. -/
theorem conjSubgroup_def (g : G) (H : Subgroup G) : M.conjSubgroup g H = M.conj g rfl := rfl

/-- Pointwise evaluation of `M.conjSubgroup g H` agrees with `M.conj g rfl`. -/
@[simp, grind =] theorem conjSubgroup_apply (g : G) (H : Subgroup G) (m : M.obj H) :
    M.conjSubgroup g H m = M.conj g rfl m := rfl

/-- Pointwise identity law for restriction along `H ≤ H`. -/
@[simp, grind =] theorem res_refl_apply (H : Subgroup G) (m : M.obj H) :
    M.res (le_rfl : H ≤ H) m = m := DFunLike.congr_fun (M.res_refl H) m

/-- Pointwise contravariant composition law for restriction along `J ≤ K ≤ H`. -/
@[simp, grind =] theorem res_comp_apply {J K H} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj H) :
    M.res h₁ (M.res h₂ m) = M.res (h₁.trans h₂) m := DFunLike.congr_fun (M.res_comp h₁ h₂) m

/-- Pointwise identity law for transfer along `H ≤ H`. -/
@[simp, grind =] theorem tr_refl_apply (H : Subgroup G) (m : M.obj H) :
    M.tr (le_rfl : H ≤ H) m = m := DFunLike.congr_fun (M.tr_refl H) m

/-- Pointwise covariant composition law for transfer along `J ≤ K ≤ H`. -/
@[simp, grind =] theorem tr_comp_apply {J K H} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj J) :
    M.tr h₂ (M.tr h₁ m) = M.tr (h₁.trans h₂) m := DFunLike.congr_fun (M.tr_comp h₁ h₂) m

/-- Pointwise identity law for conjugation by `1 : G`. -/
@[simp, grind =] theorem conj_one_apply (H : Subgroup G) (h : H.map (MulAut.conj 1).toMonoidHom = H)
    (m : M.obj H) : M.conj 1 h m = m := DFunLike.congr_fun (M.conj_one H h) m

/-- A Mackey functor `M` is cohomological if `tr_K^H ∘ res_K^H = [H : K] • id` for `K ≤ H`. -/
def IsCohomological : Prop :=
  ∀ ⦃K H : Subgroup G⦄ (h : K ≤ H), (M.tr h).comp (M.res h) = K.relIndex H • LinearMap.id

/-- Pointwise characterization of `MackeyFunctor.IsCohomological`. -/
@[grind =] theorem isCohomological_iff : M.IsCohomological ↔ ∀ ⦃K H : Subgroup G⦄ (h : K ≤ H),
    (M.tr h).comp (M.res h) = K.relIndex H • LinearMap.id := Iff.rfl

private lemma conj_inv_comp_conj {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (h' : K.map (MulAut.conj g⁻¹).toMonoidHom = H) :
    (M.conj g⁻¹ h').comp (M.conj g h) = LinearMap.id := by
  rw [M.conj_mul g g⁻¹ h h' (by simpa [inv_mul_cancel] using map_conj_one_eq H)]
  simpa [inv_mul_cancel] using M.conj_one H _

/-- Conjugation `R`-linear equivalence `M(H) ≃ₗ[R] M(K)` induced by `g ∈ G` with `g H g⁻¹ = K`. -/
def conjEquiv {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K) :
    M.obj H ≃ₗ[R] M.obj K :=
  LinearEquiv.ofLinearMap (M.conj g h) (M.conj g⁻¹ (map_conj_inv_eq_of_map_conj_eq h))
    (by simpa using conj_inv_comp_conj M g⁻¹ (map_conj_inv_eq_of_map_conj_eq h) (by simpa using h))
    (by exact conj_inv_comp_conj M g h (map_conj_inv_eq_of_map_conj_eq h))

/-- Forward evaluation of `M.conjEquiv g h` agrees with `M.conj g h`. -/
@[simp, grind =] theorem conjEquiv_apply {H K} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K)
    (m : M.obj H) : M.conjEquiv g h m = M.conj g h m := rfl

/-- Inverse evaluation of `M.conjEquiv g h` agrees with `M.conj g⁻¹`. -/
@[simp, grind =] theorem conjEquiv_symm_apply {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (m : M.obj K) :
    (M.conjEquiv g h).symm m = M.conj g⁻¹ (map_conj_inv_eq_of_map_conj_eq h) m := rfl

/-- Canonical subgroup-equality transport `M(H) ≃ₗ[R] M(K)` obtained from `conjEquiv` at `g = 1`. -/
def congrObj {H K : Subgroup G} (h : H = K) : M.obj H ≃ₗ[R] M.obj K :=
  M.conjEquiv 1 ((map_conj_one_eq H).trans h)

/-- Definitional formula for `M.congrObj h` via `M.conjEquiv 1`. -/
theorem congrObj_def {H K : Subgroup G} (h : H = K) :
    M.congrObj h = M.conjEquiv 1 ((map_conj_one_eq H).trans h) := rfl

/-- Pointwise evaluation of `M.congrObj h` agrees with `M.conj 1`. -/
@[simp, grind =] theorem congrObj_apply {H K : Subgroup G} (h : H = K) (m : M.obj H) :
    M.congrObj h m = M.conj 1 ((map_conj_one_eq H).trans h) m := rfl

/-- Transport along `rfl : H = H` is the identity linear equivalence on `M(H)`. -/
@[simp, grind =] theorem congrObj_rfl (H : Subgroup G) :
    M.congrObj (rfl : H = H) = LinearEquiv.refl R (M.obj H) := by ext m; simp

/-- Compatibility of conjugation maps with subgroup-equality transport `congrObj`. -/
theorem conj_eq_congrObj_comp_conj {H K K' : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (hKK' : K = K') :
    M.conj g (h.trans hKK') = (M.congrObj hKK').toLinearMap.comp (M.conj g h) := by
  have hm := M.conj_mul g 1 h ((map_conj_one_eq K).trans hKK') (by simpa using h.trans hKK')
  ext m; simpa [congrObj_def, one_mul] using (DFunLike.congr_fun hm m).symm

private lemma conj_congr_elem {H K : Subgroup G} {g₁ g₂ : G} (hg : g₁ = g₂)
    (h₁ : H.map (MulAut.conj g₁).toMonoidHom = K) (h₂ : H.map (MulAut.conj g₂).toMonoidHom = K) :
    M.conj g₁ h₁ = M.conj g₂ h₂ := by subst hg; rfl

/-- Representation of the normalizer `N_G(H)` on `M(H)` induced by subgroup conjugation. -/
def normalizerRepresentation (H : Subgroup G) :
    Representation R (Subgroup.normalizer (H : Set G)) (M.obj H) where
  toFun n := M.conj (n : G) (Subgroup.mem_normalizer_iff_map_conj_eq.mp n.2)
  map_one' := M.conj_one H (map_conj_one_eq H)
  map_mul' n₁ n₂ := (M.conj_mul (n₂ : G) (n₁ : G) (Subgroup.mem_normalizer_iff_map_conj_eq.mp n₂.2)
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp n₁.2)
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp (n₁ * n₂).2)).symm

/-- Pointwise evaluation of `M.normalizerRepresentation H` at `n ∈ N_G(H)`. -/
@[simp, grind =] theorem normalizerRepresentation_apply (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) (m : M.obj H) : M.normalizerRepresentation H n m =
      M.conj (n : G) (Subgroup.mem_normalizer_iff_map_conj_eq.mp n.2) m := rfl

/-- Triviality of `normalizerRepresentation` on `H.subgroupOf (N_G(H))`. -/
theorem normalizerRepresentation_eq_id_of_mem (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) (hn : (n : G) ∈ H) :
    M.normalizerRepresentation H n = LinearMap.id :=
  M.conj_mem hn (Subgroup.mem_normalizer_iff_map_conj_eq.mp n.2)

/-- Canonical Weyl-group representation of `W_G(H) = N_G(H) ⧸ H` on `M(H)`. -/
def weylRepresentation (H : Subgroup G) : Representation R H.normalizerQuotient (M.obj H) :=
  H.normalizerQuotientLift _ (M.normalizerRepresentation_eq_id_of_mem H)

/-- Canonical `DistribMulAction` of the Weyl group `W_G(H) = N_G(H) ⧸ H` on `M(H)`. -/
scoped instance instWeylDistribMulAction (H : Subgroup G) :
    DistribMulAction H.normalizerQuotient (M.obj H) where
  smul w m := M.weylRepresentation H w m; smul_zero w := map_zero (M.weylRepresentation H w)
  smul_add w := map_add (M.weylRepresentation H w)
  one_smul m := by change (M.weylRepresentation H 1) m = m; rw [map_one]; rfl
  mul_smul w₁ w₂ m := by change (M.weylRepresentation H (w₁ * w₂)) m = _; rw [map_mul]; rfl

/-- `R`-linearity (`SMulCommClass`) of the canonical Weyl-group action on `M(H)`. -/
scoped instance instWeylSMulCommClass (H : Subgroup G) :
    SMulCommClass R H.normalizerQuotient (M.obj H) :=
  ⟨fun r w m ↦ (map_smul (M.weylRepresentation H w) r m).symm⟩

/-- Action of a Weyl-group coset `QuotientGroup.mk n` on `M(H)` agrees with conjugation by `n`. -/
@[simp, grind =] theorem weyl_mk_smul (H : Subgroup G) (n : Subgroup.normalizer (H : Set G))
    (m : M.obj H) : (QuotientGroup.mk n : H.normalizerQuotient) • m =
      M.conj (n : G) (Subgroup.mem_normalizer_iff_map_conj_eq.mp n.2) m := rfl

/-- Individual Mackey summand `μ_{H, K}(s) = tr_{K ⊓ s H s⁻¹}^K ∘ c_s ∘ res_{H ⊓ s⁻¹ K s}^H`. -/
def mackeySummand (H K : Subgroup G) (s : G) : M.obj H →ₗ[R] M.obj K :=
  (M.tr (inf_le_left : K ⊓ H.map (MulAut.conj s).toMonoidHom ≤ K)).comp
    ((M.conj s (map_conj_inf_map_conj_inv_eq H K s)).comp (M.res inf_le_left))

/-- Definitional formula for `M.mackeySummand H K s` as `tr ∘ conj s ∘ res`. -/
theorem mackeySummand_def (H K : Subgroup G) (s : G) : M.mackeySummand H K s =
    (M.tr (inf_le_left : K ⊓ H.map (MulAut.conj s).toMonoidHom ≤ K)).comp
      ((M.conj s (map_conj_inf_map_conj_inv_eq H K s)).comp (M.res inf_le_left)) := rfl

/-- Pointwise evaluation of `M.mackeySummand H K s`. -/
@[simp, grind =] theorem mackeySummand_apply (H K : Subgroup G) (s : G) (m : M.obj H) :
    M.mackeySummand H K s m =
      M.tr inf_le_left (M.conj s (map_conj_inf_map_conj_inv_eq H K s) (M.res inf_le_left m)) := rfl

/-- Representative independence of Mackey summands: if `s₂ = k * s₁ * h` with `k ∈ K` and `h ∈ H`,
then `M.mackeySummand H K s₂ = M.mackeySummand H K s₁`. -/
theorem mackeySummand_eq_of_mem_doubleCoset {H K : Subgroup G} {s₁ s₂ k h : G} (hk : k ∈ K)
    (hh : h ∈ H) (hs : s₂ = k * s₁ * h) : M.mackeySummand H K s₂ = M.mackeySummand H K s₁ := by
  subst hs; have hA := map_conj_inv_mackey_dom hk hh (s₁ := s₁)
  have hA' : (H ⊓ K.map (MulAut.conj (k * s₁ * h)⁻¹).toMonoidHom).map
      (MulAut.conj h).toMonoidHom = H ⊓ K.map (MulAut.conj s₁⁻¹).toMonoidHom := by
    simpa using map_conj_inv_eq_of_map_conj_eq hA
  have hB := map_conj_mackey_cod hk hh (s₁ := s₁)
  have hres : M.res (inf_le_left : H ⊓ K.map (MulAut.conj (k * s₁ * h)⁻¹).toMonoidHom ≤ H) =
      (M.conj h⁻¹ hA).comp (M.res inf_le_left) := by
    rw [← LinearMap.comp_id (M.res inf_le_left),
      ← M.conj_mem (H.inv_mem hh) (map_conj_eq_self_of_mem (H.inv_mem hh))]
    exact (M.conj_res h⁻¹ inf_le_left hA _ inf_le_left).symm
  have htr : M.tr (inf_le_left : K ⊓ H.map (MulAut.conj s₁).toMonoidHom ≤ K) =
      (M.tr inf_le_left).comp (M.conj k hB) := by
    rw [← LinearMap.id_comp (M.tr inf_le_left), ← M.conj_mem hk (map_conj_eq_self_of_mem hk)]
    exact M.conj_tr k inf_le_left hB _ inf_le_left
  have hks := map_conj_mul_eq (map_conj_inf_map_conj_inv_eq H K s₁) hB
  have hconj₂ : M.conj (k * s₁ * h) (map_conj_inf_map_conj_inv_eq H K (k * s₁ * h)) =
      (M.conj k hB).comp ((M.conj s₁ (map_conj_inf_map_conj_inv_eq H K s₁)).comp (M.conj h hA')) :=
    by rw [← M.conj_mul h (k * s₁) hA' hks _, ← M.conj_mul s₁ k _ hB hks, LinearMap.comp_assoc]
  have hconj₁ : (M.conj h hA').comp (M.conj h⁻¹ hA) = LinearMap.id := by
    simpa using conj_inv_comp_conj M h⁻¹ hA (by simpa using hA')
  calc M.mackeySummand H K (k * s₁ * h) = ((M.tr inf_le_left).comp (M.conj k hB)).comp
        ((M.conj s₁ _).comp (((M.conj h hA').comp (M.conj h⁻¹ hA)).comp (M.res inf_le_left))) := by
          change (M.tr _).comp ((M.conj _ _).comp (M.res _)) = _; rw [hres, hconj₂]
          simp only [LinearMap.comp_assoc]
    _ = M.mackeySummand H K s₁ := by rw [← htr, hconj₁, LinearMap.id_comp]; rfl

/-- Double-coset Mackey formula for any transversal `r D ∈ L` of `D ∈ (K ⊓ L) \ L / (H ⊓ L)`. -/
theorem res_comp_tr_eq_finsum_transversal {H K L : Subgroup G} (hHL : H ≤ L) (hKL : K ≤ L)
    (r : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L) → L)
    (hr : ∀ D, DoubleCoset.mk (K.subgroupOf L) (H.subgroupOf L) (r D) = D) :
    (M.res hKL).comp (M.tr hHL) = ∑ᶠ D, M.mackeySummand H K (r D : G) := by
  rw [M.mackey hHL hKL]; refine finsum_congr fun D ↦ ?_
  obtain ⟨k, hk, h, hh, hrel⟩ := DoubleCoset.eq.mp ((DoubleCoset.out_eq' D).trans (hr D).symm)
  exact (M.mackeySummand_eq_of_mem_doubleCoset hk hh
    (by simpa [Subgroup.coe_mul] using congrArg (Subtype.val : L → G) hrel)).symm

/-- Normalized Higman–Maschke transfer section `σ_{K, H} = u⁻¹ • tr_K^H : M(K) →ₗ[R] M(H)`. -/
def transferSection {K H : Subgroup G} (h : K ≤ H) {u : Rˣ} (hu : (u : R) = (K.relIndex H : R)) :
    M.obj K →ₗ[R] M.obj H where
  toFun x := (↑u⁻¹ : R) • M.tr h x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' r x := by
    have hcomm : (↑u⁻¹ : R) * r = r * (↑u⁻¹ : R) := by
      calc (↑u⁻¹ : R) * r = (↑u⁻¹ : R) * (r * (u : R)) * (↑u⁻¹ : R) := by
              rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
        _ = r * (↑u⁻¹ : R) := by
              rw [← (hu ▸ Nat.cast_commute (K.relIndex H) r : (u : R) * r = r * (u : R)),
                ← mul_assoc, Units.inv_mul, one_mul]
    rw [map_smul, RingHom.id_apply, smul_smul, hcomm, smul_smul]

/-- Pointwise evaluation of `M.transferSection h hu` scales `M.tr h` by `u⁻¹`. -/
@[simp, grind =] theorem transferSection_apply {K H : Subgroup G} (h : K ≤ H) {u : Rˣ}
    (hu : (u : R) = (K.relIndex H : R)) (x : M.obj K) :
    M.transferSection h hu x = (↑u⁻¹ : R) • M.tr h x := rfl

/-- If `x ∈ H` normalizes `K ≤ H` (`x K x⁻¹ = K`), `c_{x, K, K}` fixes `range (res_K^H)`. -/
theorem conj_res_eq_self_of_mem {K H : Subgroup G} (h : K ≤ H) {x : G} (hx : x ∈ H)
    (hK : K.map (MulAut.conj x).toMonoidHom = K) (m : M.obj H) :
    M.conj x hK (M.res h m) = M.res h m :=
  (DFunLike.congr_fun (M.conj_res x h hK (map_conj_eq_self_of_mem hx) h) m).trans
    (congrArg (M.res h) (DFunLike.congr_fun (M.conj_mem hx (map_conj_eq_self_of_mem hx)) m))

/-- When `K` is normal in `H`, `c_{x, K, K}` fixes `res_K^H m` for every `x ∈ H`. -/
theorem conj_res_eq_self_of_normal {K H : Subgroup G} (h : K ≤ H) [(K.subgroupOf H).Normal]
    {x : G} (hx : x ∈ H) (m : M.obj H) :
    M.conj x (map_conj_eq_of_normal_subgroupOf h hx) (M.res h m) = M.res h m :=
  M.conj_res_eq_self_of_mem h hx (map_conj_eq_of_normal_subgroupOf h hx) m
end Methods

/-- For a cohomological Mackey functor, `transferSection` is a left inverse to `res_K^H`. -/
@[grind =] theorem transferSection_comp_res {M : MackeyFunctor.{v, u, w} R G}
    (hM : M.IsCohomological) {K H : Subgroup G} (h : K ≤ H) {u : Rˣ}
    (hu : (u : R) = (K.relIndex H : R)) :
    (M.transferSection h hu).comp (M.res h) = LinearMap.id := by
  ext m
  have htr : M.tr h (M.res h m) = K.relIndex H • m := by simpa using DFunLike.congr_fun (hM h) m
  simp only [LinearMap.comp_apply, transferSection_apply, htr, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- Injectivity of `res_K^H` for cohomological `M` when `[H : K]` casts to a unit in `R`. -/
theorem res_injective_of_isCohomological {M : MackeyFunctor.{v, u, w} R G} (hM : M.IsCohomological)
    {K H : Subgroup G} (h : K ≤ H) {u : Rˣ} (hu : (u : R) = (K.relIndex H : R)) :
    Function.Injective (M.res h) :=
  Function.LeftInverse.injective (g := M.transferSection h hu) fun m ↦
    DFunLike.congr_fun (transferSection_comp_res hM h hu) m

/-- Morphism of Mackey functors `M → N`, commuting with restriction, transfer, and conjugation. -/
@[ext] structure Hom (M N : MackeyFunctor.{v, u, w} R G) where
  /-- Component `R`-linear map `M(H) →ₗ[R] N(H)` at a subgroup `H ≤ G`. -/
  app : ∀ H : Subgroup G, M.obj H →ₗ[R] N.obj H
  /-- Commutation with restriction maps. -/
  naturality_res {K H : Subgroup G} (h : K ≤ H) : (app K).comp (M.res h) = (N.res h).comp (app H)
  /-- Commutation with transfer maps. -/
  naturality_tr {K H : Subgroup G} (h : K ≤ H) : (app H).comp (M.tr h) = (N.tr h).comp (app K)
  /-- Commutation with subgroup conjugation maps. -/
  naturality_conj {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K) :
    (app K).comp (M.conj g h) = (N.conj g h).comp (app H)

namespace Hom
variable {M N P : MackeyFunctor.{v, u, w} R G}
/-- Identity morphism on a Mackey functor `M`. -/
def id (M : MackeyFunctor.{v, u, w} R G) : Hom M M :=
  ⟨fun _ ↦ LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Component of the identity morphism `Hom.id M` at a subgroup `H` is `LinearMap.id`. -/
@[simp, grind =] theorem id_app (M : MackeyFunctor.{v, u, w} R G) (H : Subgroup G) :
    (id M).app H = LinearMap.id := rfl

/-- Composition of morphisms of Mackey functors. -/
def comp (η : Hom M N) (θ : Hom N P) : Hom M P where
  app H := (θ.app H).comp (η.app H)
  naturality_res h := by rw [LinearMap.comp_assoc, η.naturality_res h, ← LinearMap.comp_assoc,
    θ.naturality_res h, LinearMap.comp_assoc]
  naturality_tr h := by rw [LinearMap.comp_assoc, η.naturality_tr h, ← LinearMap.comp_assoc,
    θ.naturality_tr h, LinearMap.comp_assoc]
  naturality_conj g h := by rw [LinearMap.comp_assoc, η.naturality_conj g h,
    ← LinearMap.comp_assoc, θ.naturality_conj g h, LinearMap.comp_assoc]

/-- Component of the composite morphism `η.comp θ` at a subgroup `H`. -/
@[simp, grind =] theorem comp_app (η : Hom M N) (θ : Hom N P) (H : Subgroup G) :
    (η.comp θ).app H = (θ.app H).comp (η.app H) := rfl

/-- Zero morphism between Mackey functors. -/
instance instZero : Zero (Hom M N) := ⟨⟨fun _ ↦ 0, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp,
  fun _ _ ↦ by ext; simp⟩⟩

/-- Component of the zero morphism `(0 : Hom M N)` at a subgroup `H` is `0`. -/
@[simp, grind =] theorem zero_app (H : Subgroup G) : (0 : Hom M N).app H = 0 := rfl

/-- Pointwise addition of morphisms of Mackey functors. -/
instance instAdd : Add (Hom M N) := ⟨fun η θ ↦ ⟨fun H ↦ η.app H + θ.app H,
  fun h ↦ by rw [LinearMap.add_comp, LinearMap.comp_add, η.naturality_res h, θ.naturality_res h],
  fun h ↦ by rw [LinearMap.add_comp, LinearMap.comp_add, η.naturality_tr h, θ.naturality_tr h],
  fun g h ↦ by rw [LinearMap.add_comp, LinearMap.comp_add, η.naturality_conj, θ.naturality_conj]⟩⟩

/-- Component of the sum `η + θ` at a subgroup `H`. -/
@[simp, grind =] theorem add_app (η θ : Hom M N) (H : Subgroup G) :
    (η + θ).app H = η.app H + θ.app H := rfl

/-- Pointwise `ℕ`-scalar multiplication on `MackeyFunctor.Hom M N`. -/
instance instSMulNat : SMul ℕ (Hom M N) := ⟨fun n η ↦ ⟨fun H ↦ n • η.app H,
  fun h ↦ by ext m; simpa using congrArg (n • ·) (DFunLike.congr_fun (η.naturality_res h) m),
  fun h ↦ by ext m; simpa using congrArg (n • ·) (DFunLike.congr_fun (η.naturality_tr h) m),
  fun g h ↦ by ext m; simpa using congrArg (n • ·) (DFunLike.congr_fun (η.naturality_conj g h) m)⟩⟩

/-- Additive commutative monoid structure on `MackeyFunctor.Hom M N`. -/
instance instAddCommMonoid : AddCommMonoid (Hom M N) := Function.Injective.addCommMonoid Hom.app
  (fun _ _ h ↦ Hom.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end Hom

/-- Category structure on `MackeyFunctor R G`. -/
instance instCategory : Category (MackeyFunctor.{v, u, w} R G) where
  Hom := Hom; id := Hom.id; comp := Hom.comp; id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Component of the categorical identity `𝟙 M` at a subgroup `H` is `LinearMap.id`. -/
@[simp, grind =] theorem category_id_app (M : MackeyFunctor.{v, u, w} R G) (H : Subgroup G) :
    (𝟙 M : M ⟶ M).app H = LinearMap.id := rfl

/-- Component of the categorical composite `η ≫ θ` at a subgroup `H`. -/
@[simp, grind =] theorem category_comp_app {M N P : MackeyFunctor.{v, u, w} R G} (η : M ⟶ N)
    (θ : N ⟶ P) (H : Subgroup G) : (η ≫ θ).app H = (θ.app H).comp (η.app H) := rfl

section Prod
variable (M N : MackeyFunctor.{v, u, w} R G)
/-- Componentwise binary direct sum `M ⊕ N` of Mackey functors, `(M.prod N).obj H = M(H) × N(H)`. -/
def prod : MackeyFunctor.{v, u, w} R G where
  obj H := M.obj H × N.obj H; res h := (M.res h).prodMap (N.res h)
  tr h := (M.tr h).prodMap (N.tr h); conj g h := (M.conj g h).prodMap (N.conj g h)
  res_refl _ := by rw [M.res_refl, N.res_refl]; rfl
  res_comp h₁ h₂ := by rw [← M.res_comp h₁ h₂, ← N.res_comp h₁ h₂]; rfl
  tr_refl _ := by rw [M.tr_refl, N.tr_refl]; rfl
  tr_comp h₁ h₂ := by rw [← M.tr_comp h₁ h₂, ← N.tr_comp h₁ h₂]; rfl
  conj_one H h := by rw [M.conj_one H h, N.conj_one H h]; rfl
  conj_mul g₁ g₂ h₁ h₂ h := by rw [← M.conj_mul g₁ g₂ h₁ h₂ h, ← N.conj_mul g₁ g₂ h₁ h₂ h]; rfl
  conj_mem hh heq := by rw [M.conj_mem hh heq, N.conj_mem hh heq]; rfl
  conj_res g hKH hK hH hK'H' := LinearMap.ext fun p ↦ Prod.ext
    (DFunLike.congr_fun (M.conj_res g hKH hK hH hK'H') p.1)
    (DFunLike.congr_fun (N.conj_res g hKH hK hH hK'H') p.2)
  conj_tr g hKH hK hH hK'H' := LinearMap.ext fun p ↦ Prod.ext
    (DFunLike.congr_fun (M.conj_tr g hKH hK hH hK'H') p.1)
    (DFunLike.congr_fun (N.conj_tr g hKH hK hH hK'H') p.2)
  mackey {H K L} hHL hKL := by classical
    cases nonempty_fintype
      (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
    change ((M.res hKL).comp (M.tr hHL)).prodMap ((N.res hKL).comp (N.tr hHL)) = _
    rw [M.mackey hHL hKL, N.mackey hHL hKL, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]; exact LinearMap.ext fun _ ↦ Prod.ext
      (by simp only [LinearMap.prodMap_apply, LinearMap.sum_apply, Prod.fst_sum]; rfl)
      (by simp only [LinearMap.prodMap_apply, LinearMap.sum_apply, Prod.snd_sum]; rfl)

/-- Underlying module of the binary product Mackey functor `M.prod N` at a subgroup `H`. -/
theorem prod_obj (H : Subgroup G) : (M.prod N).obj H = (M.obj H × N.obj H) := rfl

/-- Restriction on `M.prod N` acts componentwise on `M(H) × N(H)`. -/
@[simp, grind =] theorem prod_res_apply {K H : Subgroup G} (h : K ≤ H) (x : M.obj H × N.obj H) :
    (M.prod N).res h x = (M.res h x.1, N.res h x.2) := rfl

/-- Transfer on `M.prod N` acts componentwise on `M(K) × N(K)`. -/
@[simp, grind =] theorem prod_tr_apply {K H : Subgroup G} (h : K ≤ H) (x : M.obj K × N.obj K) :
    (M.prod N).tr h x = (M.tr h x.1, N.tr h x.2) := rfl

/-- Conjugation on `M.prod N` acts componentwise on `M(H) × N(H)`. -/
@[simp, grind =] theorem prod_conj_apply {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (x : M.obj H × N.obj H) :
    (M.prod N).conj g h x = (M.conj g h x.1, N.conj g h x.2) := rfl
end Prod
end Semiring

section Ring
variable {R : Type v} [Ring R] {G : Type u} [Group G] [Finite G]
/-- Internal direct-sum decomposition `M(K) = range(res_K^H) ⊕ ker(σ_{K, H})` over a ring `R`. -/
theorem isCompl_range_res_ker_transferSection {M : MackeyFunctor.{v, u, w} R G}
    (hM : M.IsCohomological) {K H : Subgroup G} (h : K ≤ H) {u : Rˣ}
    (hu : (u : R) = (K.relIndex H : R)) :
    let _ : ∀ L, AddCommGroup (M.obj L) := fun _ ↦ Module.addCommMonoidToAddCommGroup R
    IsCompl (LinearMap.range (M.res h)) (LinearMap.ker (M.transferSection h hu)) := by
  let _ : ∀ L, AddCommGroup (M.obj L) := fun _ ↦ Module.addCommMonoidToAddCommGroup R
  let proj := (M.res h).rangeRestrict.comp (M.transferSection h hu)
  have hker : LinearMap.ker proj = LinearMap.ker (M.transferSection h hu) := by
    ext x; simp only [LinearMap.mem_ker, proj, LinearMap.comp_apply, Subtype.ext_iff,
      LinearMap.codRestrict_apply, Submodule.coe_zero]
    exact ⟨fun hx ↦ res_injective_of_isCohomological hM h hu (by simpa using hx),
      fun hx ↦ by simp [hx]⟩
  have hproj : ∀ x : LinearMap.range (M.res h), proj x = x := fun ⟨_, m, hm⟩ ↦ Subtype.ext <| by
    subst hm; exact congrArg (M.res h) (DFunLike.congr_fun (transferSection_comp_res hM h hu) m)
  simpa [hker] using LinearMap.isCompl_of_proj hproj

section OrbitMethods
variable (M : MackeyFunctor.{v, u, w} R G)
private lemma res_comp_conj_congr {H K L₁ L₂ : Subgroup G} {g₁ g₂ : G} (hL : L₁ = L₂)
    (hHL₁ : H ≤ L₁) (hHL₂ : H ≤ L₂) (h₁ : K.map (MulAut.conj g₁).toMonoidHom = L₁)
    (h₂ : K.map (MulAut.conj g₂).toMonoidHom = L₂) (hk : g₁⁻¹ * g₂ ∈ K) :
    (M.res hHL₁).comp (M.conj g₁ h₁) = (M.res hHL₂).comp (M.conj g₂ h₂) := by
  subst hL; have hgk : K.map (MulAut.conj (g₁ * (g₁⁻¹ * g₂))).toMonoidHom = L₁ := by simpa using h₂
  rw [conj_congr_elem M (by simp) h₂ hgk,
    ← M.conj_mul (g₁⁻¹ * g₂) g₁ (map_conj_eq_self_of_mem hk) h₁ hgk,
    M.conj_mem hk (map_conj_eq_self_of_mem hk), LinearMap.comp_id]

private lemma conj_inv_comp_tr_congr {H K L₁ L₂ : Subgroup G} {g₁ g₂ : G} (hL : L₁ = L₂)
    (hHL₁ : H ≤ L₁) (hHL₂ : H ≤ L₂) (h₁ : L₁.map (MulAut.conj g₁⁻¹).toMonoidHom = K)
    (h₂ : L₂.map (MulAut.conj g₂⁻¹).toMonoidHom = K) (hk : g₁⁻¹ * g₂ ∈ K) :
    (M.conj g₁⁻¹ h₁).comp (M.tr hHL₁) = (M.conj g₂⁻¹ h₂).comp (M.tr hHL₂) := by
  subst hL; have hkinv : (g₁⁻¹ * g₂)⁻¹ ∈ K := K.inv_mem hk
  have hgk := map_conj_mul_eq h₁ (map_conj_eq_self_of_mem hkinv)
  rw [conj_congr_elem M (by simp [mul_inv_rev, mul_assoc]) h₂ hgk,
    ← M.conj_mul g₁⁻¹ (g₁⁻¹ * g₂)⁻¹ h₁ (map_conj_eq_self_of_mem hkinv) hgk,
    M.conj_mem hkinv (map_conj_eq_self_of_mem hkinv), LinearMap.id_comp]

/-- Contravariant orbit-category map `M^*(f) : M(K) →ₗ[R] M(H)` induced by `f : H ⟶ K`. -/
noncomputable def orbitContravariantMap {H K : MulAction.OrbitCat G} (f : H ⟶ K) :
    M.obj K.subgroup →ₗ[R] M.obj H.subgroup :=
  (M.res (orbit_apply_one_subconj f (QuotientGroup.out_eq' _).symm)).comp
    (M.conj (f ((1 : G) : G ⧸ H.subgroup)).out rfl)

/-- Characterization of `orbitContravariantMap` on any representative `g` with `f(1 · H) = g K`. -/
theorem orbitContravariantMap_eq_of_apply_one {H K : MulAction.OrbitCat G} (f : H ⟶ K) {g : G}
    (hf : f ((1 : G) : G ⧸ H.subgroup) = (g : G ⧸ K.subgroup)) :
    M.orbitContravariantMap f = (M.res (orbit_apply_one_subconj f hf)).comp (M.conj g rfl) :=
  res_comp_conj_congr M (orbit_subconj_eq f hf) _ _ rfl rfl
    (QuotientGroup.eq.mp ((QuotientGroup.out_eq' _).trans hf))

/-- Covariant orbit-category map `M_*(f) : M(H) →ₗ[R] M(K)` induced by `f : H ⟶ K`. -/
noncomputable def orbitCovariantMap {H K : MulAction.OrbitCat G} (f : H ⟶ K) :
    M.obj H.subgroup →ₗ[R] M.obj K.subgroup :=
  (M.conj (f ((1 : G) : G ⧸ H.subgroup)).out⁻¹ (map_conj_inv_eq_of_map_conj_eq rfl)).comp
    (M.tr (orbit_apply_one_subconj f (QuotientGroup.out_eq' _).symm))

/-- Characterization of `orbitCovariantMap` on any representative `g` with `f(1 · H) = g K`. -/
theorem orbitCovariantMap_eq_of_apply_one {H K : MulAction.OrbitCat G} (f : H ⟶ K) {g : G}
    (hf : f ((1 : G) : G ⧸ H.subgroup) = (g : G ⧸ K.subgroup)) : M.orbitCovariantMap f =
    (M.conj g⁻¹ (map_conj_inv_eq_of_map_conj_eq rfl)).comp (M.tr (orbit_apply_one_subconj f hf)) :=
  conj_inv_comp_tr_congr M (orbit_subconj_eq f hf) _ _ _ _
    (QuotientGroup.eq.mp ((QuotientGroup.out_eq' _).trans hf))

/-- The identity orbit morphism induces `LinearMap.id` under `M.orbitContravariantMap`. -/
@[simp, grind =] theorem orbitContravariantMap_id (H : MulAction.OrbitCat G) :
    M.orbitContravariantMap (𝟙 H) = LinearMap.id := by
  have hf : (𝟙 H) ((1 : G) : G ⧸ H.subgroup) = ((1 : G) : G ⧸ H.subgroup) := rfl
  rw [M.orbitContravariantMap_eq_of_apply_one (𝟙 H) hf,
    res_comp_conj_congr M (map_conj_one_eq H.subgroup) _ le_rfl rfl (map_conj_one_eq H.subgroup)
      (by simp), M.res_refl, M.conj_one H.subgroup (map_conj_one_eq H.subgroup), LinearMap.id_comp]

/-- The identity orbit morphism induces `LinearMap.id` under `M.orbitCovariantMap`. -/
@[simp, grind =] theorem orbitCovariantMap_id (H : MulAction.OrbitCat G) :
    M.orbitCovariantMap (𝟙 H) = LinearMap.id := by
  have hf : (𝟙 H) ((1 : G) : G ⧸ H.subgroup) = ((1 : G) : G ⧸ H.subgroup) := rfl
  have h1 : H.subgroup.map (MulAut.conj (1 : G)⁻¹).toMonoidHom = H.subgroup := by
    simpa using map_conj_one_eq H.subgroup
  rw [M.orbitCovariantMap_eq_of_apply_one (𝟙 H) hf,
    conj_inv_comp_tr_congr M (map_conj_one_eq H.subgroup) _ le_rfl _ h1 (by simp), M.tr_refl,
    LinearMap.comp_id, conj_congr_elem M inv_one h1 (map_conj_one_eq H.subgroup), M.conj_one]

/-- Contravariant functoriality of `orbitContravariantMap` on composable orbit morphisms. -/
theorem orbitContravariantMap_comp {H K L : MulAction.OrbitCat G} (f₁ : H ⟶ K) (f₂ : K ⟶ L) :
    M.orbitContravariantMap (f₁ ≫ f₂) =
    (M.orbitContravariantMap f₁).comp (M.orbitContravariantMap f₂) := by
  have hf₁ := (QuotientGroup.out_eq' (f₁ ((1 : G) : G ⧸ H.subgroup))).symm
  have hf₂ := (QuotientGroup.out_eq' (f₂ ((1 : G) : G ⧸ K.subgroup))).symm
  have hf₁₂ := orbit_comp_apply_one f₁ f₂ hf₁ hf₂
  rw [M.orbitContravariantMap_eq_of_apply_one f₁ hf₁,
    M.orbitContravariantMap_eq_of_apply_one f₂ hf₂,
    M.orbitContravariantMap_eq_of_apply_one (f₁ ≫ f₂) hf₁₂]
  have hsub₂ := orbit_apply_one_subconj f₂ hf₂
  have hmapL := (map_conj_mul_eq (H := L.subgroup) (g₁ := (f₂ ((1 : G) : G ⧸ K.subgroup)).out)
    (g₂ := (f₁ ((1 : G) : G ⧸ H.subgroup)).out) rfl rfl).symm
  have hle' : K.subgroup.map _ ≤ L.subgroup.map _ := hmapL ▸ Subgroup.map_mono hsub₂
  calc (M.res (orbit_apply_one_subconj (f₁ ≫ f₂) hf₁₂)).comp (M.conj _ rfl) = (M.res _).comp
          (((M.res hle').comp (M.conj _ hmapL)).comp (M.conj _ rfl)) := by
        rw [← M.res_comp (orbit_apply_one_subconj f₁ hf₁) hle', ← M.conj_mul _ _ rfl hmapL rfl,
          LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = ((M.res _).comp (M.conj _ rfl)).comp ((M.res hsub₂).comp (M.conj _ rfl)) := by
        rw [← M.conj_res _ hsub₂ rfl hmapL hle']; simp only [LinearMap.comp_assoc]

/-- Covariant functoriality of `orbitCovariantMap` on composable orbit morphisms. -/
theorem orbitCovariantMap_comp {H K L : MulAction.OrbitCat G} (f₁ : H ⟶ K) (f₂ : K ⟶ L) :
    M.orbitCovariantMap (f₁ ≫ f₂) =
      (M.orbitCovariantMap f₂).comp (M.orbitCovariantMap f₁) := by
  set g₁ := (f₁ ((1 : G) : G ⧸ H.subgroup)).out; set g₂ := (f₂ ((1 : G) : G ⧸ K.subgroup)).out
  have hf₁ : f₁ ((1 : G) : G ⧸ H.subgroup) = (g₁ : G ⧸ K.subgroup) := (QuotientGroup.out_eq' _).symm
  have hf₂ : f₂ ((1 : G) : G ⧸ K.subgroup) = (g₂ : G ⧸ L.subgroup) := (QuotientGroup.out_eq' _).symm
  have hf₁₂ := orbit_comp_apply_one f₁ f₂ hf₁ hf₂
  rw [M.orbitCovariantMap_eq_of_apply_one f₁ hf₁, M.orbitCovariantMap_eq_of_apply_one f₂ hf₂,
    M.orbitCovariantMap_eq_of_apply_one (f₁ ≫ f₂) hf₁₂]
  have hsub₂ := orbit_apply_one_subconj f₂ hf₂
  have hmapL := (map_conj_mul_eq (H := L.subgroup) (g₁ := g₂) (g₂ := g₁) rfl rfl).symm
  have hle' : K.subgroup.map _ ≤ L.subgroup.map _ := hmapL ▸ Subgroup.map_mono hsub₂
  have hmapL_inv := map_conj_inv_eq_of_map_conj_eq hmapL
  have hmul := map_conj_mul_eq hmapL_inv (map_conj_inv_eq_of_map_conj_eq rfl)
  calc (M.conj (g₁ * g₂)⁻¹ _).comp (M.tr (orbit_apply_one_subconj (f₁ ≫ f₂) hf₁₂))
      = (M.conj g₂⁻¹ _).comp (((M.conj g₁⁻¹ hmapL_inv).comp (M.tr hle')).comp (M.tr _)) := by
        rw [conj_congr_elem M (mul_inv_rev g₁ g₂) (map_conj_inv_eq_of_map_conj_eq rfl) hmul,
          ← M.conj_mul g₁⁻¹ g₂⁻¹ hmapL_inv (map_conj_inv_eq_of_map_conj_eq rfl) hmul,
          ← M.tr_comp (orbit_apply_one_subconj f₁ hf₁) hle']; simp only [LinearMap.comp_assoc]
    _ = ((M.conj g₂⁻¹ _).comp (M.tr hsub₂)).comp ((M.conj g₁⁻¹ _).comp (M.tr _)) := by
        rw [M.conj_tr g₁⁻¹ hle' (map_conj_inv_eq_of_map_conj_eq rfl) hmapL_inv hsub₂,
          LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- Contravariant Bredon coefficient system `(MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat R`. -/
noncomputable def toContravariantOrbitFunctor : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{w} R :=
  let _ : ∀ L, AddCommGroup (M.obj L) := fun _ ↦ Module.addCommMonoidToAddCommGroup R
  { obj := fun H ↦ ModuleCat.of R (M.obj H.unop.subgroup)
    map := fun f ↦ ModuleCat.ofHom (M.orbitContravariantMap f.unop)
    map_id := fun H ↦ by ext x; exact DFunLike.congr_fun (M.orbitContravariantMap_id H.unop) x
    map_comp := fun f g ↦ by ext x; exact DFunLike.congr_fun (M.orbitContravariantMap_comp _ _) x }

/-- Covariant Bredon coefficient system `MulAction.OrbitCat G ⥤ ModuleCat R`. -/
noncomputable def toCovariantOrbitFunctor : MulAction.OrbitCat G ⥤ ModuleCat.{w} R :=
  let _ : ∀ L, AddCommGroup (M.obj L) := fun _ ↦ Module.addCommMonoidToAddCommGroup R
  { obj := fun H ↦ ModuleCat.of R (M.obj H.subgroup)
    map := fun f ↦ ModuleCat.ofHom (M.orbitCovariantMap f)
    map_id := fun H ↦ by ext x; exact DFunLike.congr_fun (M.orbitCovariantMap_id H) x
    map_comp := fun f₁ f₂ ↦ by ext x; exact DFunLike.congr_fun (M.orbitCovariantMap_comp f₁ f₂) x }
end OrbitMethods

/-- Functoriality of `toContravariantOrbitFunctor` across morphisms of Mackey functors. -/
noncomputable def contravariantOrbitBridgeFunctor :
    MackeyFunctor.{v, u, w} R G ⥤ ((MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{w} R) where
  obj M := M.toContravariantOrbitFunctor
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
  map {M N} η := let _ : ∀ (P : MackeyFunctor.{v, u, w} R G) L, AddCommGroup (P.obj L) :=
      fun _ _ ↦ Module.addCommMonoidToAddCommGroup R
    { app := fun H ↦ ModuleCat.ofHom (η.app H.unop.subgroup)
      naturality := fun {H K} f ↦ ModuleCat.hom_ext <| by
        have hf := (QuotientGroup.out_eq' (f.unop ((1 : G) : G ⧸ K.unop.subgroup))).symm
        change (η.app K.unop.subgroup).comp (M.orbitContravariantMap f.unop) =
          (N.orbitContravariantMap f.unop).comp (η.app H.unop.subgroup)
        rw [M.orbitContravariantMap_eq_of_apply_one f.unop hf,
          N.orbitContravariantMap_eq_of_apply_one f.unop hf, ← LinearMap.comp_assoc,
          η.naturality_res, LinearMap.comp_assoc, η.naturality_conj, ← LinearMap.comp_assoc] }

/-- Functoriality of `toCovariantOrbitFunctor` across morphisms of Mackey functors. -/
noncomputable def covariantOrbitBridgeFunctor :
    MackeyFunctor.{v, u, w} R G ⥤ (MulAction.OrbitCat G ⥤ ModuleCat.{w} R) where
  obj M := M.toCovariantOrbitFunctor
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
  map {M N} η := let _ : ∀ (P : MackeyFunctor.{v, u, w} R G) L, AddCommGroup (P.obj L) :=
      fun _ _ ↦ Module.addCommMonoidToAddCommGroup R
    { app := fun H ↦ ModuleCat.ofHom (η.app H.subgroup)
      naturality := fun {H K} f ↦ ModuleCat.hom_ext <| by
        have hf := (QuotientGroup.out_eq' (f ((1 : G) : G ⧸ H.subgroup))).symm
        change (η.app K.subgroup).comp (M.orbitCovariantMap f) =
          (N.orbitCovariantMap f).comp (η.app H.subgroup)
        rw [M.orbitCovariantMap_eq_of_apply_one f hf, N.orbitCovariantMap_eq_of_apply_one f hf,
          ← LinearMap.comp_assoc, η.naturality_conj, LinearMap.comp_assoc, η.naturality_tr,
          ← LinearMap.comp_assoc] }
end Ring

section SkyscraperAux
private lemma map_conj_top {G : Type u} [Group G] (g : G) :
    (⊤ : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊤ := by
  ext x; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; exact ⟨g⁻¹ * x * g, by simp [mul_assoc]⟩

private lemma top_inf_map_conj_top {G : Type u} [Group G] (g : G) :
    (⊤ : Subgroup G) ⊓ (⊤ : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊤ := by
  rw [map_conj_top, top_inf_eq]

private lemma eq_top_of_map_conj_eq_top {G : Type u} [Group G] {H : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom = ⊤) : H = ⊤ :=
  (map_conj_inv_eq_of_map_conj_eq h).symm.trans (map_conj_top g⁻¹)
variable (R : Type v) [Semiring R] (G : Type u) [Group G]
  (A : Type w) [AddCommMonoid A] [Module R A]
/-- Covariant transfer `R`-linear map for `topSkyscraper`, vanishing on proper subgroups. -/
noncomputable def topSkyscraperTr (K H : Subgroup G) :
    (PLift (K = ⊤) → A) →ₗ[R] (PLift (H = ⊤) → A) := by classical
  exact { toFun := fun f _ ↦ if hK : K = ⊤ then f (.up hK) else 0
          map_add' := fun _ _ ↦ funext fun _ ↦ by split_ifs <;> simp
          map_smul' := fun _ _ ↦ funext fun _ ↦ by split_ifs <;> simp }

private lemma topSkyscraperTr_apply_pos {K H : Subgroup G} (hK : K = ⊤)
    (f : PLift (K = ⊤) → A) (x : PLift (H = ⊤)) :
    topSkyscraperTr R G A K H f x = f (.up hK) := by simp [topSkyscraperTr, hK]

private lemma topSkyscraperTr_of_ne_top {K H : Subgroup G} (hK : K ≠ ⊤) :
    topSkyscraperTr R G A K H = 0 :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [topSkyscraperTr, hK]
end SkyscraperAux

section Examples
variable (R : Type v) [Semiring R] (G : Type u) [Group G] [Finite G]
  (A : Type w) [AddCommMonoid A] [Module R A]
private lemma index_mackey_sum_relIndex {H K L : Subgroup G} (hKL : K ≤ L) :
    H.relIndex L = ∑ᶠ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
      (K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom).relIndex K := by classical
  let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
    Fintype.ofFinite _
  have hrel : (H.subgroupOf L).index = H.relIndex L := rfl
  rw [finsum_eq_sum_of_fintype, ← hrel,
    TauCeti.index_eq_sum_relIndex_mackeySubgroup (H.subgroupOf L) (K.subgroupOf L)]
  exact Finset.sum_congr rfl fun D _ ↦ by
    rw [mackeySubgroup_subgroupOf_eq (Quotient.out D), Subgroup.relIndex_subgroupOf hKL]

/-- Constant Mackey functor `const R G A`, with value `A` and transfer `tr_K^H = [H : K] • id_A`. -/
noncomputable def const : MackeyFunctor.{v, u, w} R G where
  obj _ := A; res _ := LinearMap.id; tr {K H} _ := K.relIndex H • LinearMap.id
  conj _ _ := LinearMap.id; res_refl _ := rfl; res_comp _ _ := rfl; tr_refl _ := by simp
  tr_comp {J K H} hJK hKH := by
    ext a; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← mul_smul, mul_comm, Subgroup.relIndex_mul_relIndex J K H hJK hKH]
  conj_one _ _ := rfl; conj_mul _ _ _ _ _ := rfl; conj_mem _ _ := rfl; conj_res _ _ _ _ _ := rfl
  conj_tr {K H K' H'} g _ hK hH _ := by
    ext a; simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [← hK, ← hH, Subgroup.relIndex_map_map_of_injective K H (MulAut.conj g).injective]
  mackey {H K L} _ hKL := by classical
    cases nonempty_fintype
      (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
    rw [LinearMap.id_comp, finsum_eq_sum_of_fintype, index_mackey_sum_relIndex G hKL,
      finsum_eq_sum_of_fintype]; ext a; simp [LinearMap.sum_apply, Finset.sum_smul]

/-- Underlying module of the constant Mackey functor `const R G A` at a subgroup `H`. -/
theorem const_obj (H : Subgroup G) : (const R G A).obj H = A := rfl

/-- Restriction on `const R G A` is the identity on `A`. -/
@[simp, grind =] theorem const_res_apply {K H} (h : K ≤ H) (a : A) :
    (const R G A).res h a = a := rfl

/-- Transfer along `K ≤ H` on `const R G A` multiplies by the relative index `[H : K]`. -/
@[simp, grind =] theorem const_tr_apply {K H} (h : K ≤ H) (a : A) :
    (const R G A).tr h a = K.relIndex H • a := rfl

/-- Conjugation on `const R G A` is the identity on `A`. -/
@[simp, grind =] theorem const_conj_apply {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (a : A) : (const R G A).conj g h a = a := rfl

/-- The constant Mackey functor `const R G A` is cohomological. -/
theorem isCohomological_const : (const R G A).IsCohomological :=
  fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Top-skyscraper Mackey functor `topSkyscraper R G A`, valued `A` at `⊤` and `0` on `H ≠ ⊤`. -/
noncomputable def topSkyscraper : MackeyFunctor.{v, u, w} R G where
  obj H := PLift (H = ⊤) → A; tr {K H} _ := topSkyscraperTr R G A K H
  res {_ _} h := { toFun := fun f x ↦ f ⟨by exact top_unique (x.down ▸ h)⟩
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  conj {_ _} _ h := { toFun := fun f x ↦ f ⟨by exact eq_top_of_map_conj_eq_top (h.trans x.down)⟩
                      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  res_refl _ := LinearMap.ext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
  res_comp _ _ := LinearMap.ext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
  tr_refl _ := by exact LinearMap.ext fun _ ↦ funext fun ⟨h⟩ ↦ topSkyscraperTr_apply_pos R G A h _ _
  tr_comp {J K H} hJK _ := by
    by_cases hJ : J = ⊤
    · refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
      rw [LinearMap.comp_apply, topSkyscraperTr_apply_pos R G A (top_unique (hJ ▸ hJK)),
        topSkyscraperTr_apply_pos R G A hJ, topSkyscraperTr_apply_pos R G A hJ]
    · rw [topSkyscraperTr_of_ne_top R G A hJ, topSkyscraperTr_of_ne_top R G A hJ,
        LinearMap.comp_zero]
  conj_one _ _ := LinearMap.ext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
  conj_mul _ _ _ _ _ := LinearMap.ext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
  conj_mem _ _ := LinearMap.ext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
  conj_res _ _ _ _ _ := LinearMap.ext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
  conj_tr {K H K' H'} _ _ hK hH _ := by
    by_cases hKt : K = ⊤
    · have hK't : K' = ⊤ := by rw [← hK, hKt, map_conj_top]
      refine LinearMap.ext fun f ↦ funext fun ⟨hH'⟩ ↦ ?_
      change topSkyscraperTr R G A K H f ⟨eq_top_of_map_conj_eq_top (hH.trans hH')⟩ =
        topSkyscraperTr R G A K' H' _ ⟨hH'⟩
      rw [topSkyscraperTr_apply_pos R G A hKt, topSkyscraperTr_apply_pos R G A hK't]; rfl
    · have hK't : K' ≠ ⊤ := fun hc ↦ hKt (eq_top_of_map_conj_eq_top (hK.trans hc))
      rw [topSkyscraperTr_of_ne_top R G A hKt, topSkyscraperTr_of_ne_top R G A hK't,
        LinearMap.comp_zero, LinearMap.zero_comp]
  mackey {H K L} hHL _ := by
    by_cases hH : H = ⊤
    · by_cases hK : K = ⊤
      · have hL : L = ⊤ := top_unique (hH ▸ hHL); subst hH; subst hK; subst hL
        let _ : Unique (DoubleCoset.Quotient ((⊤ : Subgroup G).subgroupOf ⊤ : Set (⊤ : Subgroup G))
            ((⊤ : Subgroup G).subgroupOf ⊤ : Set (⊤ : Subgroup G))) := ⟨⟨DoubleCoset.mk _ _ 1⟩,
          fun D ↦ Quotient.inductionOn' D fun x ↦
            DoubleCoset.eq.mpr ⟨x⁻¹, Subgroup.mem_top _, 1, Subgroup.mem_top _, by simp⟩⟩
        rw [finsum_unique]; refine LinearMap.ext fun f ↦ funext fun ⟨h0⟩ ↦ ?_
        change topSkyscraperTr R G A ⊤ ⊤ f ⟨h0⟩ = topSkyscraperTr R G A _ ⊤ _ ⟨h0⟩
        rw [topSkyscraperTr_apply_pos R G A rfl,
          topSkyscraperTr_apply_pos R G A (top_inf_map_conj_top _)]; rfl
      · exact LinearMap.ext fun _ ↦ funext fun ⟨hk⟩ ↦ (hK hk).elim
    · rw [topSkyscraperTr_of_ne_top R G A hH, LinearMap.comp_zero]
      symm; refine (finsum_congr fun D ↦ ?_).trans finsum_zero
      have hne : K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom ≠ ⊤ := fun hc ↦
        hH (eq_top_of_map_conj_eq_top (top_unique (hc ▸ inf_le_right)))
      rw [topSkyscraperTr_of_ne_top R G A hne]; exact LinearMap.zero_comp _

/-- Linear equivalence `(topSkyscraper R G A).obj ⊤ ≃ₗ[R] A`. -/
def topSkyscraperObjTopEquiv : (topSkyscraper R G A).obj ⊤ ≃ₗ[R] A :=
  { toFun := fun f ↦ f (.up rfl), invFun := fun a _ ↦ a
    left_inv := fun _ ↦ funext fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Forward evaluation of `topSkyscraperObjTopEquiv R G A` evaluates at `.up rfl`. -/
@[simp, grind =] theorem topSkyscraperObjTopEquiv_apply (f : (topSkyscraper R G A).obj ⊤) :
    topSkyscraperObjTopEquiv R G A f = f (.up rfl) := rfl

/-- Inverse of `topSkyscraperObjTopEquiv R G A` produces the constant function `a`. -/
@[simp, grind =] theorem topSkyscraperObjTopEquiv_symm_apply (a : A)
    (h : PLift ((⊤ : Subgroup G) = ⊤)) : (topSkyscraperObjTopEquiv R G A).symm a h = a := rfl

/-- On any proper subgroup `H ≠ ⊤`, `(topSkyscraper R G A).obj H` is a subsingleton. -/
theorem subsingleton_topSkyscraper_obj {H : Subgroup G} (hH : H ≠ ⊤) :
    Subsingleton ((topSkyscraper R G A).obj H) := ⟨fun _ _ ↦ funext fun ⟨h⟩ ↦ (hH h).elim⟩
end Examples

section SeparationWitnesses
/-- The constant Mackey functor `const ℤ (Multiplicative (ZMod 2)) ℤ` is cohomological. -/
theorem isCohomological_const_int_zmod2 : (const ℤ (Multiplicative (ZMod 2)) ℤ).IsCohomological :=
  isCohomological_const ℤ (Multiplicative (ZMod 2)) ℤ

/-- `topSkyscraper ℤ (Multiplicative (ZMod 2)) ℤ` is not cohomological. -/
theorem not_isCohomological_topSkyscraper_int_zmod2 :
    ¬ (topSkyscraper ℤ (Multiplicative (ZMod 2)) ℤ).IsCohomological := by
  intro hcoh; set G₂ := Multiplicative (ZMod 2)
  have hbot : (⊥ : Subgroup G₂) ≠ ⊤ := fun hbt ↦ one_ne_zero (Multiplicative.ofAdd.injective
    (Subgroup.mem_bot.mp (hbt.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2)))))
  have hcard : (⊥ : Subgroup G₂).relIndex ⊤ = 2 := by rw [Subgroup.relIndex_top_right,
    Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 2]
  let x₁ : (topSkyscraper ℤ G₂ ℤ).obj ⊤ := fun _ ↦ (1 : ℤ)
  have hrhs := DFunLike.congr_fun (hcoh (bot_le : (⊥ : Subgroup G₂) ≤ ⊤)) x₁
  rw [LinearMap.comp_apply, show (topSkyscraper ℤ G₂ ℤ).tr bot_le = 0 from
    topSkyscraperTr_of_ne_top ℤ G₂ ℤ hbot, LinearMap.zero_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hcard, two_nsmul] at hrhs
  have hval : (0 : ℤ) = (1 : ℤ) + 1 := congrFun hrhs (.up rfl); omega

/-- Domain-authentic `[Nontrivial]` witness of a cohomological Mackey functor. -/
theorem exists_nontrivial_isCohomological : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (M : MackeyFunctor.{0, 0, 0} ℤ G), Nontrivial G ∧ Nontrivial (M.obj ⊤) ∧ M.IsCohomological :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, const ℤ _ ℤ,
    inferInstance, (inferInstance : Nontrivial ℤ), isCohomological_const _ _ _⟩

/-- Domain-authentic `[Nontrivial]` witness of a non-cohomological Mackey functor. -/
theorem exists_nontrivial_not_isCohomological : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (M : MackeyFunctor.{0, 0, 0} ℤ G), Nontrivial G ∧ Nontrivial (M.obj ⊤) ∧ ¬ M.IsCohomological :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, topSkyscraper ℤ _ ℤ,
    inferInstance, ⟨⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h (.up rfl))⟩⟩,
    not_isCohomological_topSkyscraper_int_zmod2⟩
end SeparationWitnesses
end MackeyFunctor
end AlgebraicTopology

namespace Representation
section FixedPointMackeyFunctor
variable {R : Type v} [Semiring R] {G : Type u} [Group G]
  {V : Type w} [AddCommMonoid V] [Module R V]
/-- The `H`-fixed submodule `V^H = { v : V | ∀ h ∈ H, ρ h v = v }` of `ρ : Representation R G V`. -/
def subgroupFixedSubmodule (ρ : Representation R G V) (H : Subgroup G) : Submodule R V where
  carrier := Set.ofPred fun v : V ↦ ∀ h ∈ H, ρ h v = v; zero_mem' _ _ := map_zero _
  add_mem' hv hw h hh := by rw [map_add, hv h hh, hw h hh]
  smul_mem' r v hv h hh := by rw [map_smul, hv h hh]

/-- Underlying carrier set of `ρ.subgroupFixedSubmodule H`. -/
theorem subgroupFixedSubmodule_def (ρ : Representation R G V) (H : Subgroup G) :
    (ρ.subgroupFixedSubmodule H : Set V) = Set.ofPred fun v : V ↦ ∀ h ∈ H, ρ h v = v := rfl

/-- Membership characterization of the `H`-fixed submodule `ρ.subgroupFixedSubmodule H`. -/
@[simp, grind =] theorem mem_subgroupFixedSubmodule_iff (ρ : Representation R G V)
    (H : Subgroup G) (v : V) : v ∈ ρ.subgroupFixedSubmodule H ↔ ∀ h ∈ H, ρ h v = v := Iff.rfl

/-- Well-defined evaluation of `ρ` on a left coset `u K ∈ H ⧸ K` applied to `v ∈ V^K`. -/
def fixedPointCosetAct (ρ : Representation R G V) {K : Subgroup G} (H : Subgroup G)
    (v : ρ.subgroupFixedSubmodule K) (q : H ⧸ K.subgroupOf H) : V :=
  Quotient.liftOn' q (fun u : H ↦ ρ (u : G) v.1) fun u₁ u₂ hrel ↦ by
    have hk : (u₁ : G)⁻¹ * (u₂ : G) ∈ K :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
    calc ρ (u₁ : G) v.1 = ρ (u₁ : G) (ρ ((u₁ : G)⁻¹ * (u₂ : G)) v.1) := by rw [v.2 _ hk]
      _ = ρ (u₂ : G) v.1 := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

/-- Evaluation of `ρ.fixedPointCosetAct H v` on a coset representative `QuotientGroup.mk u`. -/
@[simp, grind =] theorem fixedPointCosetAct_mk (ρ : Representation R G V) {K : Subgroup G}
    (H : Subgroup G) (v : ρ.subgroupFixedSubmodule K) (u : H) :
    ρ.fixedPointCosetAct H v (QuotientGroup.mk u) = ρ (u : G) v.1 := rfl

private def cosetEquivOfMulEquiv {A B : Type u} [Group A] [Group B] (S : Subgroup A)
    (T : Subgroup B) (e : A ≃* B) (hST : ∀ x : A, x ∈ S ↔ e x ∈ T) : A ⧸ S ≃ B ⧸ T where
  toFun := Quotient.map' e fun _ _ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢; rw [← map_inv, ← map_mul]; exact (hST _).mp h
  invFun := Quotient.map' e.symm fun _ _ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]; exact (hST _).mpr (by simpa using h)
  left_inv q := QuotientGroup.induction_on q fun u ↦
    congrArg QuotientGroup.mk (e.symm_apply_apply u)
  right_inv q := QuotientGroup.induction_on q fun u ↦
    congrArg QuotientGroup.mk (e.apply_symm_apply u)

private noncomputable def conjSubgroupEquiv {H H' : Subgroup G} (g : G)
    (hH : H.map (MulAut.conj g).toMonoidHom = H') : H ≃* H' :=
  ((MulAut.conj g).subgroupMap H).trans (MulEquiv.subgroupCongr hH)

private noncomputable def conjCosetEquiv {K H K' H' : Subgroup G} (g : G)
    (hK : K.map (MulAut.conj g).toMonoidHom = K') (hH : H.map (MulAut.conj g).toMonoidHom = H') :
    H ⧸ K.subgroupOf H ≃ H' ⧸ K'.subgroupOf H' :=
  cosetEquivOfMulEquiv _ _ (conjSubgroupEquiv g hH) fun x ↦ by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, ← hK, Subgroup.mem_map]
    exact ⟨fun hx ↦ ⟨(x : G), hx, rfl⟩, fun ⟨_, hzK, hzx⟩ ↦ (MulAut.conj g).injective hzx ▸ hzK⟩

private noncomputable def mackeySubgroupOfCosetEquiv {H K L : Subgroup G} (hKL : K ≤ L)
    (D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :
    ((K.subgroupOf L) ⧸ (TauCeti.mackeySubgroup D.out (H.subgroupOf L)
      (K.subgroupOf L)).subgroupOf (K.subgroupOf L)) ≃
      (K ⧸ (K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom).subgroupOf K) :=
  cosetEquivOfMulEquiv _ _ (Subgroup.subgroupOfEquivOfLe hKL) fun _ ↦ by
    rw [AlgebraicTopology.mackeySubgroup_subgroupOf_eq]; rfl

/-- Transfer `R`-linear map `V^K →ₗ[R] V^H` on a finite group `G`, summing over `H ⧸ K`. -/
noncomputable def fixedPointTr [Finite G] (ρ : Representation R G V) (K H : Subgroup G) :
    ρ.subgroupFixedSubmodule K →ₗ[R] ρ.subgroupFixedSubmodule H where
  toFun v := ⟨∑ᶠ q : H ⧸ K.subgroupOf H, ρ.fixedPointCosetAct H v q, by classical
    let _ : Fintype G := Fintype.ofFinite G
    intro h hh; rw [finsum_eq_sum_of_fintype, map_sum]
    have hsmul : ∀ q : H ⧸ K.subgroupOf H,
        ρ h (ρ.fixedPointCosetAct H v q) = ρ.fixedPointCosetAct H v ((⟨h, hh⟩ : H) • q) :=
      fun q ↦ QuotientGroup.induction_on q fun u ↦ by
        change ρ h (ρ (u : G) v.1) = ρ ((⟨h, hh⟩ * u : H) : G) v.1
        rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    simp_rw [hsmul]; exact Equiv.sum_comp (MulAction.toPerm (⟨h, hh⟩ : H)) _⟩
  map_add' x y := Subtype.ext <| by
    have hadd : ρ.fixedPointCosetAct H (x + y) =
        fun q ↦ ρ.fixedPointCosetAct H x q + ρ.fixedPointCosetAct H y q :=
      funext fun q ↦ QuotientGroup.induction_on q fun u ↦ map_add (ρ (u : G)) x.1 y.1
    change (∑ᶠ q, ρ.fixedPointCosetAct H (x + y) q) = _ + _
    rw [hadd, finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  map_smul' r x := Subtype.ext <| by
    have hs : ρ.fixedPointCosetAct H (r • x) = fun q ↦ r • ρ.fixedPointCosetAct H x q :=
      funext fun q ↦ QuotientGroup.induction_on q fun u ↦ map_smul (ρ (u : G)) r x.1
    change (∑ᶠ q, ρ.fixedPointCosetAct H (r • x) q) = r • ∑ᶠ q, ρ.fixedPointCosetAct H x q
    rw [hs, (smul_finsum' r _).symm]; exact Set.toFinite _

/-- Underlying vector of `ρ.fixedPointTr K H v` as the finite sum over left cosets `H ⧸ K`. -/
@[simp, grind =] theorem coe_fixedPointTr_apply [Finite G] (ρ : Representation R G V)
    (K H : Subgroup G) (v : ρ.subgroupFixedSubmodule K) :
    (ρ.fixedPointTr K H v : V) = ∑ᶠ q : H ⧸ K.subgroupOf H, ρ.fixedPointCosetAct H v q := rfl

/-- Fixed-point Mackey functor `ρ.fixedPointMackeyFunctor` assigning `V^H` to each `H ≤ G`. -/
noncomputable def fixedPointMackeyFunctor [Finite G] (ρ : Representation R G V) :
    AlgebraicTopology.MackeyFunctor.{v, u, w} R G where
  obj H := ρ.subgroupFixedSubmodule H; res h := Submodule.inclusion fun _ hv k hk ↦ hv k (h hk)
  tr {K H} _ := ρ.fixedPointTr K H
  conj {H K} g h :=
    { toFun := fun v ↦ ⟨ρ g v.1, fun k hk ↦ by
        rcases Subgroup.mem_map.mp (h ▸ hk) with ⟨x, hxH, rfl⟩
        have hm : (g * x * g⁻¹) * g = g * x := by simp [mul_assoc]
        change ρ (g * x * g⁻¹) (ρ g v.1) = ρ g v.1
        rw [← mul_apply_eq_comp, ← map_mul, hm, map_mul, mul_apply_eq_comp, v.2 x hxH]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (ρ g) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (ρ g) r x.1) }
  res_refl _ := rfl; res_comp _ _ := rfl
  tr_refl H := LinearMap.ext fun v ↦ Subtype.ext <| by
    have htop : H.subgroupOf H = ⊤ := Subgroup.subgroupOf_self H
    let _ : Unique (H ⧸ H.subgroupOf H) := ⟨⟨QuotientGroup.mk 1⟩, fun q ↦
      QuotientGroup.induction_on q fun _ ↦ QuotientGroup.eq.mpr (htop.symm ▸ Subgroup.mem_top _)⟩
    rw [LinearMap.id_apply, coe_fixedPointTr_apply, finsum_unique]
    change ρ ((1 : H) : G) v.1 = v.1; rw [OneMemClass.coe_one, map_one, one_apply_eq_self]
  tr_comp {J K H} hJK hKH := LinearMap.ext fun v ↦ Subtype.ext <| by classical
    let _ : Fintype G := Fintype.ofFinite G
    change (ρ.fixedPointTr K H (ρ.fixedPointTr J K v) : V) = (ρ.fixedPointTr J H v : V)
    simp only [coe_fixedPointTr_apply]
    let eK := cosetEquivOfMulEquiv ((J.subgroupOf H).subgroupOf (K.subgroupOf H)) (J.subgroupOf K)
      (Subgroup.subgroupOfEquivOfLe hKH) fun _ ↦ Iff.rfl
    let e := (_root_.Equiv.prodCongr (_root_.Equiv.refl _) eK.symm).trans
      (Subgroup.quotientEquivProdOfLE (Subgroup.subgroupOf_mono H hJK)).symm
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    conv_lhs => rw [(QuotientGroup.out_eq' q₁).symm, fixedPointCosetAct_mk]
    simp only [coe_fixedPointTr_apply, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ QuotientGroup.induction_on q₂ fun w ↦ ?_
    have he : e (q₁, QuotientGroup.mk w) =
        QuotientGroup.mk ⟨(q₁.out : G) * (w : G), H.mul_mem q₁.out.2 (hKH w.2)⟩ := rfl
    rw [he, fixedPointCosetAct_mk, fixedPointCosetAct_mk, ← mul_apply_eq_comp, ← map_mul]
  conj_one _ _ := LinearMap.ext fun v ↦ Subtype.ext
    (by change ρ 1 v.1 = v.1; rw [map_one, one_apply_eq_self])
  conj_mul g₁ g₂ _ _ _ := LinearMap.ext fun v ↦ Subtype.ext
    (by change ρ g₂ (ρ g₁ v.1) = ρ (g₂ * g₁) v.1; rw [map_mul, mul_apply_eq_comp])
  conj_mem hh _ := LinearMap.ext fun v ↦ Subtype.ext (v.2 _ hh); conj_res _ _ _ _ _ := rfl
  conj_tr {K H K' H'} g _ hK hH _ := LinearMap.ext fun v ↦ Subtype.ext <| by classical
    let _ : Fintype G := Fintype.ofFinite G
    change ρ g (∑ᶠ q, ρ.fixedPointCosetAct H v q) = ∑ᶠ q', ρ.fixedPointCosetAct H' _ q'
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
      ← (conjCosetEquiv g hK hH).sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ QuotientGroup.induction_on q fun u ↦ ?_
    have hc : conjCosetEquiv g hK hH (QuotientGroup.mk u) =
        QuotientGroup.mk (conjSubgroupEquiv g hH u) := rfl
    have hcoe : ((conjSubgroupEquiv g hH u : H') : G) = g * (u : G) * g⁻¹ := rfl
    rw [hc, fixedPointCosetAct_mk, fixedPointCosetAct_mk]
    change ρ g (ρ (u : G) v.1) = ρ ((conjSubgroupEquiv g hH u : H') : G) (ρ g v.1)
    rw [hcoe, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]; simp [mul_assoc]
  mackey {H K L} _ hKL := LinearMap.ext fun v ↦ Subtype.ext <| by classical
    let _ : Fintype G := Fintype.ofFinite G
    set H' : Subgroup L := H.subgroupOf L; set K' : Subgroup L := K.subgroupOf L
    let _ : Fintype (DoubleCoset.Quotient (K' : Set L) (H' : Set L)) := Fintype.ofFinite _
    change (∑ᶠ q : L ⧸ H', ρ.fixedPointCosetAct L v q) = _; rw [finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]; change ∑ q : L ⧸ H', ρ.fixedPointCosetAct L v q =
      ((∑ D : DoubleCoset.Quotient (K' : Set L) (H' : Set L),
        (ρ.fixedPointTr _ K).comp (_ : ρ.subgroupFixedSubmodule H →ₗ[R] _)) v : V)
    rw [LinearMap.sum_apply, Submodule.coe_sum,
      TauCeti.sum_mackeyQuotientEquiv H' K' Quotient.out DoubleCoset.out_eq']
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    simp only [LinearMap.comp_apply, coe_fixedPointTr_apply, finsum_eq_sum_of_fintype]
    rw [← (mackeySubgroupOfCosetEquiv (H := H) hKL D).symm.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ QuotientGroup.induction_on u fun k ↦ ?_
    have heD : (mackeySubgroupOfCosetEquiv (H := H) hKL D).symm (QuotientGroup.mk k) =
        QuotientGroup.mk (⟨⟨(k : G), hKL k.2⟩, k.2⟩ : K') := rfl
    have hmq := (TauCeti.mackeyQuotientEquiv_apply H' K' Quotient.out DoubleCoset.out_eq'
        ⟨D, QuotientGroup.mk (⟨⟨(k : G), hKL k.2⟩, k.2⟩ : K')⟩).trans
      (TauCeti.mackeyCoset_mk D.out H' K' _)
    have hmkL : (QuotientGroup.mk (((⟨⟨(k : G), hKL k.2⟩, k.2⟩ : K') : L) * D.out) : L ⧸ H') =
        QuotientGroup.mk (⟨(k : G), hKL k.2⟩ * Quotient.out D : L) := rfl
    rw [heD, hmq, hmkL, fixedPointCosetAct_mk, fixedPointCosetAct_mk]
    change ρ (((⟨(k : G), hKL k.2⟩ : L) * Quotient.out D : L) : G) v.1 =
      ρ (k : G) (ρ ((Quotient.out D : L) : G) v.1)
    rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]

/-- Underlying module of `ρ.fixedPointMackeyFunctor` at `H` is `ρ.subgroupFixedSubmodule H`. -/
theorem fixedPointMackeyFunctor_obj [Finite G] (ρ : Representation R G V)
    (H : Subgroup G) : ρ.fixedPointMackeyFunctor.obj H = ρ.subgroupFixedSubmodule H := rfl

/-- Restriction in `ρ.fixedPointMackeyFunctor` preserves the underlying vector in `V`. -/
@[simp, grind =] theorem coe_fixedPointMackeyFunctor_res_apply [Finite G]
    (ρ : Representation R G V) {K H : Subgroup G} (h : K ≤ H)
    (v : ρ.fixedPointMackeyFunctor.obj H) : (ρ.fixedPointMackeyFunctor.res h v).1 = v.1 := rfl

/-- Transfer in `ρ.fixedPointMackeyFunctor` along `K ≤ H` equals `ρ.fixedPointTr K H`. -/
@[simp, grind =] theorem fixedPointMackeyFunctor_tr [Finite G] (ρ : Representation R G V)
    {K H : Subgroup G} (h : K ≤ H) : ρ.fixedPointMackeyFunctor.tr h = ρ.fixedPointTr K H := rfl

/-- Conjugation by `g` in `ρ.fixedPointMackeyFunctor` acts on underlying vectors by `ρ g`. -/
@[simp, grind =] theorem coe_fixedPointMackeyFunctor_conj_apply [Finite G]
    (ρ : Representation R G V) {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (v : ρ.fixedPointMackeyFunctor.obj H) :
    (ρ.fixedPointMackeyFunctor.conj g h v).1 = ρ g v.1 := rfl

/-- The fixed-point Mackey functor `ρ.fixedPointMackeyFunctor` is cohomological. -/
theorem isCohomological_fixedPointMackeyFunctor [Finite G] (ρ : Representation R G V) :
    ρ.fixedPointMackeyFunctor.IsCohomological :=
  fun K H h ↦ LinearMap.ext fun (v : ρ.subgroupFixedSubmodule H) ↦ Subtype.ext <| by classical
  let _ : Fintype G := Fintype.ofFinite G
  let w : ρ.subgroupFixedSubmodule K := ⟨v.1, fun k hk ↦ v.2 k (h hk)⟩
  change (ρ.fixedPointTr K H w : V) = K.relIndex H • v.1
  rw [coe_fixedPointTr_apply, finsum_eq_sum_of_fintype]
  have hconst : ∀ q, ρ.fixedPointCosetAct H w q = v.1 := fun q ↦
    QuotientGroup.induction_on q fun u ↦ v.2 (u : G) u.2
  simp [hconst, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
end FixedPointMackeyFunctor
end Representation
