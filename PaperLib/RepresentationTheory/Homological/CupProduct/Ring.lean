module

public import PaperLib.RepresentationTheory.Homological.CupProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import PaperLib.RepresentationTheory.Homological.CupProduct.Properties
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Graded Cohomology Ring and Nontrivial Cup-Square Witnesses

This module specializes the Alexander--Whitney cup product to trivial `k`-coefficients
(`trivialCup`), equips `CohomologyRing k G = ⨁ n : ℕ, H^n(G, k)` with its graded-commutative
`k`-algebra structure, constructs contravariant pullback `k`-algebra homomorphisms
`cohomologyRingMap`, and establishes separation witnesses on `C₂ = Multiplicative (ZMod 2)` versus
`PUnit`.

## Main declarations

* `groupCohomology.trivialCup`: `k`-bilinear cup product on trivial `k`-coefficients.
* `groupCohomology.instGOneGroupCohomologyTrivial`,
  `groupCohomology.instGMulGroupCohomologyTrivial`,
  `groupCohomology.instGRingGroupCohomologyTrivial`,
  `groupCohomology.instGAlgebraGroupCohomologyTrivial`: externally graded ring and `k`-algebra
  instances on `n ↦ H^n(G, k)`.
* `groupCohomology.CohomologyRing`: the graded cohomology ring `⨁ n : ℕ, H^n(G, k)`.
* `groupCohomology.of_mul_of_gradedComm`: Koszul graded commutativity of homogeneous products.
* `groupCohomology.cohomologyRingMap`: contravariant `k`-algebra homomorphism along `φ : G' →* G`.
* `groupCohomology.exists_trivialCup_self_ne_zero_zmod_two`,
  `groupCohomology.subsingleton_groupCohomology_punit_succ`: mod-`2` cup-square non-vanishing on
  `C₂` versus positive-degree vanishing on `PUnit`.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace groupCohomology

section GradedCohomologyRing

/-- Cohomology cup product on trivial `k`-coefficients `H^p(G, k) →ₗ[k] H^q(G, k) →ₗ[k] H^r(G, k)`
for `p + q = r`, defined via `(λ_ (Rep.trivial k G k)).hom`. -/
def trivialCup (k G : Type u) [CommRing k] [Group G] (p q r : ℕ) (hpq : p + q = r) :
    (groupCohomology (Rep.trivial k G k) p : Type u) →ₗ[k]
      (groupCohomology (Rep.trivial k G k) q : Type u) →ₗ[k]
        (groupCohomology (Rep.trivial k G k) r : Type u) :=
  cupWith (M := Rep.trivial k G k) (N := Rep.trivial k G k) (P := Rep.trivial k G k)
    (λ_ (Rep.trivial k G k)).hom p q r hpq

/-- Definitional unfolding of `trivialCup` via `cupWith` and the left unitor. -/
theorem trivialCup_def (k G : Type u) [CommRing k] [Group G] (p q r : ℕ) (hpq : p + q = r) :
    trivialCup k G p q r hpq =
      cupWith (M := Rep.trivial k G k) (N := Rep.trivial k G k) (P := Rep.trivial k G k)
        (λ_ (Rep.trivial k G k)).hom p q r hpq := by rfl

section TrivialCupProperties

variable {k G : Type u} [CommRing k] [Group G]

/-- Evaluation of `trivialCup` via `(λ_ (Rep.trivial k G k)).hom` and `cup`. -/
@[grind =]
theorem trivialCup_apply (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    trivialCup k G p q r hpq α β =
      map (A := Rep.trivial k G k ⊗ Rep.trivial k G k) (MonoidHom.id G)
        (λ_ (Rep.trivial k G k)).hom r
        (cup (Rep.trivial k G k) (Rep.trivial k G k) p q r hpq α β) := by
  rw [trivialCup_def, cupWith_eq_map_cup]

/-- Associativity of `trivialCup` on `H^•(G, k)`. -/
theorem trivialCup_assoc {p q s pq qs r : ℕ}
    (hpq : p + q = pq) (hqs : q + s = qs) (hr₁ : pq + s = r) (hr₂ : p + qs = r)
    (α : groupCohomology (Rep.trivial k G k) p)
    (β : groupCohomology (Rep.trivial k G k) q)
    (γ : groupCohomology (Rep.trivial k G k) s) :
    trivialCup k G pq s r hr₁ (trivialCup k G p q pq hpq α β) γ =
      trivialCup k G p qs r hr₂ α (trivialCup k G q s qs hqs β γ) := by
  let T : Rep k G := Rep.trivial k G k
  have htri : ((λ_ T).hom ▷ T : (T ⊗ T) ⊗ T ⟶ T ⊗ T) ≫ (λ_ T).hom =
      (α_ T T T).hom ≫ (T ◁ (λ_ T).hom : T ⊗ (T ⊗ T) ⟶ T ⊗ T) ≫ (λ_ T).hom := by
    have ht := MonoidalCategory.triangle (𝟙_ (Rep k G)) (𝟙_ (Rep k G))
    change ((λ_ (𝟙_ (Rep k G))).hom ▷ 𝟙_ (Rep k G)) ≫ (λ_ (𝟙_ (Rep k G))).hom =
      (α_ (𝟙_ (Rep k G)) (𝟙_ (Rep k G)) (𝟙_ (Rep k G))).hom ≫
        (𝟙_ (Rep k G) ◁ (λ_ (𝟙_ (Rep k G))).hom) ≫ (λ_ (𝟙_ (Rep k G))).hom
    rw [← Category.assoc, ht, unitors_equal]
  rw [trivialCup_apply, trivialCup_apply, cup_map_left, ← ModuleCat.comp_apply, ← map_id_comp,
    htri, map_id_comp, map_id_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, cup_assoc,
    ← cup_map_right, ← trivialCup_apply, ← trivialCup_apply]

/-- Left unitality of `trivialCup` with `(H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1`. -/
@[simp]
theorem trivialCup_one_left (p : ℕ) (α : groupCohomology (Rep.trivial k G k) p) :
    trivialCup k G 0 p p (Nat.zero_add p)
      ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) α = α := by
  rw [trivialCup_apply]; exact cup_one_left (Rep.trivial k G k) p α

/-- Right unitality of `trivialCup` with `(H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1`. -/
@[simp]
theorem trivialCup_one_right (p : ℕ) (α : groupCohomology (Rep.trivial k G k) p) :
    trivialCup k G p 0 p (Nat.add_zero p) α
      ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) = α := by
  have heq : (λ_ (Rep.trivial k G k)).hom = (ρ_ (Rep.trivial k G k)).hom := unitors_equal
  rw [trivialCup_apply]
  exact (congrArg (fun μ : Rep.trivial k G k ⊗ Rep.trivial k G k ⟶ Rep.trivial k G k ↦
    map (A := Rep.trivial k G k ⊗ Rep.trivial k G k) (MonoidHom.id G) μ p _) heq).trans
    (cup_one_right (Rep.trivial k G k) p α)

/-- Koszul graded commutativity of `trivialCup`: `α ⌣ β = (-1)^(p * q) • (β ⌣ α)`. -/
theorem trivialCup_gradedComm {p q r : ℕ} (hpq : p + q = r)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    trivialCup k G p q r hpq α β =
      (-1 : k) ^ (p * q) • trivialCup k G q p r (by omega) β α := by
  have hsymm : (β_ (Rep.trivial k G k) (Rep.trivial k G k)).hom ≫
      ((λ_ (Rep.trivial k G k)).hom : Rep.trivial k G k ⊗ Rep.trivial k G k ⟶ Rep.trivial k G k) =
      (λ_ (Rep.trivial k G k)).hom := by
    ext : 2; apply TensorProduct.ext'; intro a b
    change (TensorProduct.lid k k) ((TensorProduct.comm k k k) (a ⊗ₜ b)) =
      (TensorProduct.lid k k) (a ⊗ₜ b)
    simp [smul_eq_mul, mul_comm]
  rw [trivialCup_apply, ← hsymm, map_id_comp, ModuleCat.comp_apply, cup_gradedComm, map_smul,
    ← trivialCup_apply]

/-- Contravariant pullback naturality of `trivialCup` along `φ : G' →* G`. -/
theorem map_trivialCup {G' : Type u} [Group G'] (φ : G' →* G) (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    map φ (𝟙 (Rep.trivial k G' k)) r (trivialCup k G p q r hpq α β) =
      trivialCup k G' p q r hpq
        (map φ (𝟙 (Rep.trivial k G' k)) p α) (map φ (𝟙 (Rep.trivial k G' k)) q β) := by
  let ψ : Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k := 𝟙 (Rep.trivial k G' k)
  have hcomm : (cochainsMap (A := Rep.trivial k G k ⊗ Rep.trivial k G k) (MonoidHom.id G)
        (λ_ (Rep.trivial k G k)).hom) ≫ cochainsMap φ ψ =
      cochainsMap (A := Rep.trivial k G k ⊗ Rep.trivial k G k) φ
        (ψ ⊗ₘ ψ : Rep.res φ (Rep.trivial k G k) ⊗ Rep.res φ (Rep.trivial k G k) ⟶
          Rep.trivial k G' k ⊗ Rep.trivial k G' k) ≫
        cochainsMap (A := Rep.trivial k G' k ⊗ Rep.trivial k G' k) (MonoidHom.id G')
          (λ_ (Rep.trivial k G' k)).hom := by
    ext n f g
    change (λ_ (Rep.trivial k G k)).hom.hom (f (φ ∘ g)) = (λ_ (Rep.trivial k G' k)).hom.hom
      ((ψ ⊗ₘ ψ : Rep.res φ (Rep.trivial k G k) ⊗ Rep.res φ (Rep.trivial k G k) ⟶
        Rep.trivial k G' k ⊗ Rep.trivial k G' k).hom (f (φ ∘ g)))
    exact TensorProduct.inductionOn (f (φ ∘ g)) (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by
      simp only [map_add]; exact congrArg₂ (· + ·) hx hy
  have hmap : map (A := Rep.trivial k G k ⊗ Rep.trivial k G k) (MonoidHom.id G)
        (λ_ (Rep.trivial k G k)).hom r ≫ map φ ψ r =
      map (A := Rep.trivial k G k ⊗ Rep.trivial k G k) φ
        (ψ ⊗ₘ ψ : Rep.res φ (Rep.trivial k G k) ⊗ Rep.res φ (Rep.trivial k G k) ⟶
          Rep.trivial k G' k ⊗ Rep.trivial k G' k) r ≫
        map (A := Rep.trivial k G' k ⊗ Rep.trivial k G' k) (MonoidHom.id G')
          (λ_ (Rep.trivial k G' k)).hom r := by
    change (HomologicalComplex.homologyFunctor _ _ r).map _ ≫
        (HomologicalComplex.homologyFunctor _ _ r).map _ =
      (HomologicalComplex.homologyFunctor _ _ r).map _ ≫
        (HomologicalComplex.homologyFunctor _ _ r).map _
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  change map φ ψ r (trivialCup k G p q r hpq α β) =
    trivialCup k G' p q r hpq (map φ ψ p α) (map φ ψ q β)
  rw [trivialCup_apply, ← ModuleCat.comp_apply, hmap, ModuleCat.comp_apply,
    map_cup φ ψ ψ p q r hpq α β, ← trivialCup_apply]

private theorem cast_trivialCup_eq {p q r₁ r₂ : ℕ} (h₁ : p + q = r₁) (h₂ : p + q = r₂)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    HEq (trivialCup k G p q r₁ h₁ α β) (trivialCup k G p q r₂ h₂ α β) := by
  subst h₁; subst h₂; rfl

/-- Degree-zero unit `(H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1` for `H^•(G, k)`. -/
instance instGOneGroupCohomologyTrivial :
    GradedMonoid.GOne fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u) where
  one := (H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)

/-- Graded multiplication on `n ↦ H^n(G, k)` induced by `trivialCup`. -/
instance instGMulGroupCohomologyTrivial :
    GradedMonoid.GMul fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u) where
  mul {p q} α β := trivialCup k G p q (p + q) rfl α β

/-- Externally graded ring structure on `n ↦ H^n(G, k)`. -/
instance instGRingGroupCohomologyTrivial :
    DirectSum.GRing fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u) where
  one_mul := fun ⟨n, α⟩ ↦ by
    exact Sigma.ext (Nat.zero_add n)
      ((cast_trivialCup_eq rfl (Nat.zero_add n) _ α).trans (heq_of_eq (trivialCup_one_left n α)))
  mul_one := fun ⟨n, α⟩ ↦ by
    exact Sigma.ext (Nat.add_zero n) (heq_of_eq (trivialCup_one_right n α))
  mul_assoc := fun ⟨p, α⟩ ⟨q, β⟩ ⟨s, γ⟩ ↦ by
    exact Sigma.ext (Nat.add_assoc p q s)
      ((heq_of_eq (trivialCup_assoc rfl rfl rfl (Nat.add_assoc p q s).symm α β γ)).trans
        (cast_trivialCup_eq (Nat.add_assoc p q s).symm rfl α _))
  mul_zero {p q} α := (trivialCup k G p q (p + q) rfl α).map_zero
  zero_mul {p q} β := LinearMap.congr_fun (map_zero (trivialCup k G p q (p + q) rfl)) β
  mul_add {p q} α β₁ β₂ := (trivialCup k G p q (p + q) rfl α).map_add β₁ β₂
  add_mul {p q} α₁ α₂ β := LinearMap.congr_fun ((trivialCup k G p q (p + q) rfl).map_add α₁ α₂) β
  natCast n := (n : k) • (H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)
  natCast_zero := by simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : k) • _ = (n : k) • _ + _; rw [Nat.cast_succ, add_smul, one_smul]; rfl
  intCast n := (n : k) • (H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    change (Int.negSucc n : k) • _ = -(((n + 1 : ℕ) : k) • _); rw [Int.cast_negSucc, neg_smul]

/-- Externally graded `k`-algebra structure on `n ↦ H^n(G, k)`. -/
instance instGAlgebraGroupCohomologyTrivial :
    DirectSum.GAlgebra k fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u) where
  toFun := (LinearMap.toSpanSingleton k _
    ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k))).toAddMonoidHom
  map_one := one_smul k _
  map_mul r s := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (r * s) • _ = trivialCup k G 0 0 0 rfl (r • _) (s • _)
    rw [LinearMap.map_smul₂, map_smul, trivialCup_one_left, smul_smul]
  commutes r := fun ⟨n, α⟩ ↦ by
    refine Sigma.ext ((Nat.zero_add n).trans (Nat.add_zero n).symm) ?_
    change HEq (trivialCup k G 0 n (0 + n) rfl (r • _) α)
      (trivialCup k G n 0 (n + 0) rfl α (r • _))
    have hL : trivialCup k G 0 n n (Nat.zero_add n)
        (r • (H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) α = r • α := by
      rw [LinearMap.map_smul₂, trivialCup_one_left]
    have hR : trivialCup k G n 0 n (Nat.add_zero n) α
        (r • (H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) = r • α := by
      rw [map_smul, trivialCup_one_right]
    exact (cast_trivialCup_eq rfl (Nat.zero_add n) _ α).trans
      ((heq_of_eq (hL.trans hR.symm)).trans (cast_trivialCup_eq (Nat.add_zero n) rfl α _))
  smul_def r := fun ⟨n, α⟩ ↦ by
    refine Sigma.ext (Nat.zero_add n).symm ?_
    change HEq (r • α) (trivialCup k G 0 n (0 + n) rfl (r • _) α)
    have hL : trivialCup k G 0 n n (Nat.zero_add n)
        (r • (H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) α = r • α := by
      rw [LinearMap.map_smul₂, trivialCup_one_left]
    exact (heq_of_eq hL.symm).trans (cast_trivialCup_eq (Nat.zero_add n) rfl _ α)

end TrivialCupProperties

/-- The graded cohomology ring `⨁ n : ℕ, H^n(G, k)` of `G` with trivial `k`-coefficients; carries
canonical `Ring`, `Algebra k`, and `GradedRing` (`DirectSum.summand`) instances. -/
abbrev CohomologyRing (k G : Type u) [CommRing k] [Group G] : Type u :=
  DirectSum ℕ fun n ↦ groupCohomology (Rep.trivial k G k) n

section CohomologyRingAPI

variable {k G : Type u} [CommRing k] [Group G]

/-- Homogeneous multiplication in `CohomologyRing k G` is Koszul graded-commutative:
`of p α * of q β = (-1)^(p * q) • (of q β * of p α)`. -/
theorem of_mul_of_gradedComm (p q : ℕ)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) p α *
        DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) q β =
      (-1 : k) ^ (p * q) •
        (DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) q β *
          DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) p α) := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
  refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext (Nat.add_comm p q) ?_)
  change HEq (trivialCup k G p q (p + q) rfl α β)
    ((-1 : k) ^ (p * q) • trivialCup k G q p (q + p) rfl β α)
  rw [trivialCup_gradedComm rfl α β]
  have hsmul : ∀ {r₁ r₂ : ℕ} (h₁ : q + p = r₁) (h₂ : q + p = r₂),
      HEq ((-1 : k) ^ (p * q) • trivialCup k G q p r₁ h₁ β α)
        ((-1 : k) ^ (p * q) • trivialCup k G q p r₂ h₂ β α) := by
    intro r₁ r₂ h₁ h₂; subst h₁; subst h₂; rfl
  exact hsmul (Nat.add_comm q p) rfl

private theorem cohomologyRingMap_one_aux {G' : Type u} [Group G'] (φ : G' →* G) :
    ((DirectSum.lof k ℕ (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) 0).comp
        (map (A := Rep.trivial k G k) φ (𝟙 (Rep.trivial k G' k)) 0).hom)
      (GradedMonoid.GOne.one (A := fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u))) =
    1 := by
  change DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) 0
      (map φ (𝟙 (Rep.trivial k G' k)) 0 ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k))) =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) 0
      ((H0IsoOfIsTrivial (Rep.trivial k G' k)).inv (1 : k))
  congr 1; rw [H0IsoOfIsTrivial_inv_apply, H0IsoOfIsTrivial_inv_apply]
  apply (ModuleCat.mono_iff_injective (H0Iso (Rep.trivial k G' k)).hom).1 inferInstance
  apply Subtype.ext
  have h := map_H0Iso_hom_f_apply φ (𝟙 (Rep.trivial k G' k))
    ((H0Iso (Rep.trivial k G k)).inv ⟨1, by simp [Representation.isTrivial_apply]⟩)
  rw [Iso.inv_hom_id_apply] at h ⊢; exact h

private theorem cohomologyRingMap_mul_aux {G' : Type u} [Group G'] (φ : G' →* G) {p q : ℕ}
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    ((DirectSum.lof k ℕ (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) (p + q)).comp
        (map (A := Rep.trivial k G k) φ (𝟙 (Rep.trivial k G' k)) (p + q)).hom)
      (GradedMonoid.GMul.mul (A := fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) α β) =
    ((DirectSum.lof k ℕ (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) p).comp
        (map (A := Rep.trivial k G k) φ (𝟙 (Rep.trivial k G' k)) p).hom) α *
      ((DirectSum.lof k ℕ (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) q).comp
        (map (A := Rep.trivial k G k) φ (𝟙 (Rep.trivial k G' k)) q).hom) β := by
  let F := fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)
  change DirectSum.of F (p + q) (map φ (𝟙 (Rep.trivial k G' k)) (p + q)
      (trivialCup k G p q (p + q) rfl α β)) =
    DirectSum.of F p (map φ (𝟙 (Rep.trivial k G' k)) p α) *
      DirectSum.of F q (map φ (𝟙 (Rep.trivial k G' k)) q β)
  rw [DirectSum.of_mul_of, map_trivialCup φ p q (p + q) rfl α β]; rfl

/-- Contravariant `k`-algebra homomorphism `H^•(G, k) →ₐ[k] H^•(G', k)` along `φ : G' →* G`. -/
def cohomologyRingMap {G' : Type u} [Group G'] (φ : G' →* G) :
    CohomologyRing k G →ₐ[k] CohomologyRing k G' :=
  DirectSum.toAlgebra k (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u))
    (fun n ↦ (DirectSum.lof k ℕ (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) n).comp
      (map (A := Rep.trivial k G k) φ (𝟙 (Rep.trivial k G' k)) n).hom)
    (by exact cohomologyRingMap_one_aux φ) (fun α β ↦ by exact cohomologyRingMap_mul_aux φ α β)

/-- Action of `cohomologyRingMap φ` on a homogeneous class `DirectSum.of _ n α`. -/
@[simp, grind =]
theorem cohomologyRingMap_of {G' : Type u} [Group G'] (φ : G' →* G) (n : ℕ)
    (α : groupCohomology (Rep.trivial k G k) n) :
    cohomologyRingMap (k := k) φ
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n α) =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) n
        (map (A := Rep.trivial k G k) φ (𝟙 (Rep.trivial k G' k)) n α) := by
  let ψ : Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k := 𝟙 (Rep.trivial k G' k)
  let F' := fun l ↦ (groupCohomology (Rep.trivial k G' k) l : Type u)
  exact DirectSum.toSemiring_of
    (fun m ↦ ((DirectSum.lof k ℕ F' m).comp (map φ ψ m).hom).toAddMonoidHom)
    (cohomologyRingMap_one_aux φ) (fun {i j} α' β' ↦ cohomologyRingMap_mul_aux φ α' β') n α

/-- `cohomologyRingMap` preserves homogeneous summands of every degree `n : ℕ`. -/
theorem cohomologyRingMap_mem_summand {G' : Type u} [Group G'] (φ : G' →* G) (n : ℕ)
    {x : CohomologyRing k G}
    (hx : x ∈ DirectSum.summand k (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n) :
    cohomologyRingMap φ x ∈
      DirectSum.summand k (fun m ↦ (groupCohomology (Rep.trivial k G' k) m : Type u)) n := by
  obtain ⟨α, rfl⟩ := (DirectSum.mem_summand (R := k)
    (M := fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u))).mp hx
  change cohomologyRingMap φ (DirectSum.of _ n α) ∈ _
  rw [cohomologyRingMap_of]; exact DirectSum.of_mem_summand n _

/-- Pullback along `MonoidHom.id G` is the identity `k`-algebra homomorphism on
`CohomologyRing k G`. -/
@[simp]
theorem cohomologyRingMap_id :
    cohomologyRingMap (k := k) (MonoidHom.id G) = AlgHom.id k (CohomologyRing k G) := by
  apply DirectSum.algHom_ext; intro n α; rw [cohomologyRingMap_of, map_id]; rfl

/-- Contravariant composition law `(φ ∘ ψ)^* = ψ^* ∘ φ^*` for `cohomologyRingMap`. -/
theorem cohomologyRingMap_comp {G' G'' : Type u} [Group G'] [Group G'']
    (φ : G' →* G) (ψ : G'' →* G') :
    cohomologyRingMap (k := k) (φ.comp ψ) =
      (cohomologyRingMap (k := k) ψ).comp (cohomologyRingMap (k := k) φ) := by
  apply DirectSum.algHom_ext; intro n α
  rw [AlgHom.comp_apply, cohomologyRingMap_of, cohomologyRingMap_of, cohomologyRingMap_of,
    ← ModuleCat.comp_apply]
  have hcomp := map_comp (A := Rep.trivial k G k) (B := Rep.trivial k G' k)
    (C := Rep.trivial k G'' k) φ ψ (𝟙 (Rep.trivial k G' k)) (𝟙 (Rep.trivial k G'' k)) n
  have hid : (Rep.resFunctor ψ).map
        (𝟙 (Rep.trivial k G' k) : Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k) ≫
      (𝟙 (Rep.trivial k G'' k) : Rep.res ψ (Rep.trivial k G' k) ⟶ Rep.trivial k G'' k) =
      (𝟙 (Rep.trivial k G'' k) : Rep.res (φ.comp ψ) (Rep.trivial k G k) ⟶ Rep.trivial k G'' k) := by
    ext; rfl
  exact congrArg (DirectSum.of _ n)
    (ConcreteCategory.congr_hom ((congrArg (fun u ↦ map (φ.comp ψ) u n) hid.symm).trans hcomp) α)

end CohomologyRingAPI

/-- Non-vacuity witness on `C₂ = Multiplicative (ZMod 2)` over `k = ZMod 2`: there exists a
degree-`1` class `u ∈ H¹(C₂, 𝔽₂)` whose cup square `u ⌣ u ∈ H²(C₂, 𝔽₂)` is nonzero. -/
theorem exists_trivialCup_self_ne_zero_zmod_two :
    ∃ u : groupCohomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) 1,
      trivialCup (ZMod 2) (Multiplicative (ZMod 2)) 1 1 2 rfl u u ≠ 0 := by
  let C2 := Multiplicative (ZMod 2)
  let F2 : Rep (ZMod 2) C2 := Rep.trivial (ZMod 2) C2 (ZMod 2)
  have hχ : (Multiplicative.toAdd : C2 → F2.V) ∈ cocycles₁ F2 := by
    rw [mem_cocycles₁_iff]; intro g h
    change Multiplicative.toAdd (g * h) = (Representation.trivial (ZMod 2) C2 (ZMod 2) g)
      (Multiplicative.toAdd h) + Multiplicative.toAdd g
    rw [toAdd_mul, Representation.trivial_apply, add_comm]
  have hsq : (fun gh : C2 × C2 ↦ (Multiplicative.toAdd gh.1 : F2.V) * Multiplicative.toAdd gh.2) ∈
      cocycles₂ F2 := by
    rw [mem_cocycles₂_iff]; intro g h j
    change Multiplicative.toAdd (g * h) * Multiplicative.toAdd j +
        Multiplicative.toAdd g * Multiplicative.toAdd h =
      (Representation.trivial (ZMod 2) C2 (ZMod 2) g)
        (Multiplicative.toAdd h * Multiplicative.toAdd j) +
        Multiplicative.toAdd g * Multiplicative.toAdd (h * j)
    rw [Representation.trivial_apply, toAdd_mul, toAdd_mul]; ring
  have hnot_cob : (fun gh : C2 × C2 ↦
      (Multiplicative.toAdd gh.1 : F2.V) * Multiplicative.toAdd gh.2) ∉ coboundaries₂ F2 := by
    rintro ⟨c, hc⟩
    have h11 := congr_fun hc (1, 1)
    have hss := congr_fun hc (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    change (Representation.trivial (ZMod 2) C2 (ZMod 2) 1) (c 1) - c (1 * 1) + c 1 =
      Multiplicative.toAdd (1 : C2) * Multiplicative.toAdd (1 : C2) at h11
    change (Representation.trivial (ZMod 2) C2 (ZMod 2) (Multiplicative.ofAdd 1))
        (c (Multiplicative.ofAdd 1)) - c (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) +
        c (Multiplicative.ofAdd 1) =
      Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) *
        Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) at hss
    rw [Representation.trivial_apply, mul_one, sub_self, zero_add, toAdd_one, mul_zero] at h11
    have hgen : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      rw [← ofAdd_add]; decide
    rw [Representation.trivial_apply, hgen, h11, sub_zero, toAdd_ofAdd, mul_one,
      CharTwo.add_self_eq_zero] at hss
    exact zero_ne_one hss
  refine ⟨H1π F2 ⟨Multiplicative.toAdd, hχ⟩, ?_⟩
  have hcup_eq : trivialCup (ZMod 2) C2 1 1 2 rfl
      (H1π F2 ⟨Multiplicative.toAdd, hχ⟩) (H1π F2 ⟨Multiplicative.toAdd, hχ⟩) =
      H2π F2 ⟨fun gh ↦ Multiplicative.toAdd gh.1 * Multiplicative.toAdd gh.2, hsq⟩ := by
    change cupWith (M := F2) (N := F2) (P := F2) (λ_ F2).hom 1 1 2 rfl
      (π F2 1 ((isoCocycles₁ F2).inv ⟨Multiplicative.toAdd, hχ⟩))
      (π F2 1 ((isoCocycles₁ F2).inv ⟨Multiplicative.toAdd, hχ⟩)) =
      π F2 2 ((isoCocycles₂ F2).inv ⟨fun gh ↦ Multiplicative.toAdd gh.1 * Multiplicative.toAdd gh.2,
        hsq⟩)
    rw [cupWith_π_π (M := F2) (N := F2) (P := F2), ← cocyclesMk₁_eq, ← cocyclesMk₂_eq]; congr 1
    apply (inhomogeneousCochains F2).moduleCat_iCycles_injective 2
    rw [iCocycles_mk, iCocycles_mk, iCocycles_mk]; funext g
    rw [cochainCupWith_apply (M := F2) (N := F2) (P := F2), cochainCup_apply]
    have hi1 : ∀ x : C2, (cochainsIso₁ F2).inv (⇑(⟨Multiplicative.toAdd, hχ⟩ : cocycles₁ F2))
        (fun _ : Fin 1 ↦ x) = Multiplicative.toAdd x := fun x ↦ by simp [cochainsIso₁]; rfl
    have hg0 : (fun i : Fin 1 ↦ g ⟨i.val, by omega⟩) = (fun _ : Fin 1 ↦ g 0) :=
      funext fun i ↦ by fin_cases i; rfl
    have hg1 : (fun j : Fin 1 ↦ g ⟨1 + j.val, by omega⟩) = (fun _ : Fin 1 ↦ g 1) :=
      funext fun j ↦ by fin_cases j; rfl
    have hp1 : prefixProd 1 g = g 0 := by simp
    rw [hg0, hg1, hi1 (g 0), hi1 (g 1), hp1]
    have htriv : F2.ρ (g 0) (Multiplicative.toAdd (g 1)) = Multiplicative.toAdd (g 1) := by
      simp [F2]
    rw [htriv]
    have hlid : ((λ_ F2).hom : F2 ⊗ F2 ⟶ F2).hom
        (TensorProduct.tmul (ZMod 2) (Multiplicative.toAdd (g 0)) (Multiplicative.toAdd (g 1))) =
        Multiplicative.toAdd (g 0) * Multiplicative.toAdd (g 1) := by
      simp [F2, Rep.hom_hom_leftUnitor, smul_eq_mul]
    exact hlid.trans (by simp [cochainsIso₂]; rfl)
  rw [hcup_eq, Ne, H2π_eq_zero_iff]; exact hnot_cob

/-- Separation witness: on the trivial group `PUnit`, positive-degree cohomology `H^{n+1}(1, k)`
vanishes (`Limits.IsZero`), hence is a subsingleton. -/
theorem subsingleton_groupCohomology_punit_succ {k : Type u} [CommRing k] (n : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial k PUnit k) (n + 1)) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_groupCohomology_succ_of_subsingleton (Rep.trivial k PUnit k) n)

end GradedCohomologyRing

end groupCohomology
