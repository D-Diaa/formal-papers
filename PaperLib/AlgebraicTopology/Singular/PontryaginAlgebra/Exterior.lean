module

public import PaperLib.AlgebraicTopology.Singular.PontryaginAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.AlgebraicTopology.Singular.Torus.Exterior

/-!
# Pontryagin Algebra API, Koszul Commutativity, and Torus Exterior Isomorphism

Building on `PaperLib.AlgebraicTopology.Singular.PontryaginAlgebra.Basic` and
`TauCeti.AlgebraicTopology.Singular.Torus.Exterior`, this module establishes the algebra API,
Koszul graded commutativity, universal exterior-algebra homomorphism, and torus Pontryagin
algebra isomorphism:

1. **Graded algebra API and functoriality**: homogeneous inclusions `TopCat.pontryaginLof`,
   `@[simp]` product `TopCat.pontryaginLof_mul_pontryaginLof`, unit `TopCat.one_def`,
   nontriviality `TopCat.instNontrivialPontryaginAlgebra`, and functorial `k`-algebra maps
   `TopCat.pontryaginLinearMap`, `TopCat.pontryaginAlgHom`, and `TopCat.pontryaginAlgEquivOfIso`.
2. **Koszul graded commutativity and odd-degree nilpotence**: for `[IsCommMonObj G]`, Koszul
   graded commutativity `TopCat.pontryaginLof_mul_comm`, centrality of even-degree classes
   (`TopCat.mul_comm_of_even`, `TopCat.pontryaginLof_mem_center_of_even`), unconditional
   degree-`1` square-zero vanishing `TopCat.pontryaginLof_one_sq`, `2`-torsion of odd-degree
   squares `TopCat.two_nsmul_pontryaginLof_odd_sq`, and odd-degree square vanishing without
   nontrivial `2`-torsion in `H_{4m+2}(G; k)` (in particular when `IsUnit (2 : k)`).
3. **Universal exterior-algebra homomorphism and torus algebra isomorphism**:
   `TopCat.pontryaginExteriorAlgHom` (`ExteriorAlgebra k (PontryaginHomology k G 1) →ₐ[k] H_•`),
   uniqueness, compatibility on pure wedges and `⋀[k]^n` with `TopCat.pontryaginExteriorPower`,
   naturality, bijectivity on finite tori `T^ι = TopCat.of (ι → ULift.{u} Circle)`, and the unital
   `k`-algebra isomorphism `TauCeti.torusPontryaginAlgEquiv`.

## Main declarations

* `TopCat.pontryaginLof`, `TopCat.pontryaginLof_mul_pontryaginLof`, `TopCat.one_def`,
  `TopCat.pontryaginLinearMap`, `TopCat.pontryaginAlgHom`, `TopCat.pontryaginAlgHom_id`,
  `TopCat.pontryaginAlgHom_comp`, `TopCat.pontryaginAlgEquivOfIso`
* `TopCat.pontryaginLof_mul_comm`, `TopCat.mul_comm_of_even`,
  `TopCat.pontryaginLof_mem_center_of_even`, `TopCat.pontryaginLof_one_sq`,
  `TopCat.two_nsmul_pontryaginLof_odd_sq`,
  `TopCat.pontryaginLof_odd_sq_eq_zero_of_eq_zero_of_two_nsmul`,
  `TopCat.pontryaginLof_odd_sq_eq_zero_of_isUnit_two`
* `TopCat.pontryaginExteriorAlgHom`, `TopCat.pontryaginExteriorAlgHom_unique`,
  `TopCat.pontryaginExteriorAlgHom_ιMulti`, `TopCat.pontryaginExteriorAlgHom_coe_exteriorPower`,
  `TopCat.pontryaginExteriorAlgHom_naturality`,
  `TauCeti.bijective_pontryaginExteriorAlgHom_torus`, `TauCeti.torusPontryaginAlgEquiv`
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology DirectSum

universe u

namespace TopCat

section AlgebraAPI

section BasicLof
variable (k : Type u) [CommRing k] (G : TopCat.{u})

/-- Canonical `k`-linear inclusion of `PontryaginHomology k G n` into the graded direct sum. -/
def pontryaginLof (n : ℕ) :
    PontryaginHomology k G n →ₗ[k] ⨁ m : ℕ, PontryaginHomology k G m :=
  DirectSum.lof k ℕ (PontryaginHomology k G) n

/-- Explicit unfolding of `TopCat.pontryaginLof` as `DirectSum.lof`. -/
theorem pontryaginLof_def (n : ℕ) :
    pontryaginLof k G n = DirectSum.lof k ℕ (PontryaginHomology k G) n := rfl

variable {k G}

/-- Injectivity of `TopCat.pontryaginLof`. -/
theorem pontryaginLof_injective (n : ℕ) : Function.Injective (pontryaginLof k G n) :=
  DFinsupp.single_injective

/-- `TopCat.pontryaginLof` vanishes if and only if its argument vanishes. -/
@[simp, grind =] theorem pontryaginLof_eq_zero_iff {n : ℕ} (a : PontryaginHomology k G n) :
    pontryaginLof k G n a = 0 ↔ a = 0 :=
  LinearMap.map_eq_zero_iff (pontryaginLof k G n) (pontryaginLof_injective n)

/-- Projecting `pontryaginLof k G n a` to degree `n` recovers `a`. -/
@[simp, grind =] theorem pontryaginLof_apply_same (n : ℕ) (a : PontryaginHomology k G n) :
    pontryaginLof k G n a n = a := DirectSum.lof_apply k n a

/-- Rewriting a `pontryaginMul` target degree equality into homogeneous `pontryaginLof`. -/
theorem pontryaginLof_ofHomology_pontryaginMul [MonObj G] {p q n : ℕ} (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj G)
    (b : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj G) :
    pontryaginLof k G n (.ofHomology (pontryaginMul k G p q n h a b)) =
      pontryaginLof k G (p + q) (.ofHomology (pontryaginMul k G p q (p + q) rfl a b)) := by
  subst h; rfl

/-- Homogeneous multiplication in the graded Pontryagin ring is given by `TopCat.pontryaginMul`. -/
@[simp, grind =] theorem pontryaginLof_mul_pontryaginLof [MonObj G] (p q : ℕ)
    (a : PontryaginHomology k G p) (b : PontryaginHomology k G q) :
    pontryaginLof k G p a * pontryaginLof k G q b =
      pontryaginLof k G (p + q) (.ofHomology (pontryaginMul k G p q (p + q) rfl a.val b.val)) := by
  rw [pontryaginLof_def, pontryaginLof_def, pontryaginLof_def, DirectSum.lof_eq_of,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of, PontryaginHomology.gMul_mul]

/-- The multiplicative identity of the graded Pontryagin ring is `ι₀([e_G])`. -/
theorem one_def [MonObj G] :
    (1 : ⨁ n : ℕ, PontryaginHomology k G n) =
      pontryaginLof k G 0 (.ofHomology (pontryaginUnit k G)) := rfl

/-- The algebra map `k →+* ⨁ n, PontryaginHomology k G n` sends `r` to `r • 1` in degree `0`. -/
theorem pontryaginHomology_algebraMap_apply [MonObj G] (r : k) :
    algebraMap k (⨁ n : ℕ, PontryaginHomology k G n) r =
      pontryaginLof k G 0 (r • .ofHomology (pontryaginUnit k G)) := rfl

/-- Over `[Nontrivial k]`, the graded Pontryagin ring of any `G` `[MonObj G]` is nontrivial. -/
instance instNontrivialPontryaginAlgebra [Nontrivial k] [MonObj G] :
    Nontrivial (⨁ n : ℕ, PontryaginHomology k G n) := by
  refine ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := k) ?_⟩⟩
  rw [one_def, pontryaginLof_eq_zero_iff] at h10
  have hε := congrArg (G.singularHomology₀ε (𝟙_ (ModuleCat.{u} k)))
    (congrArg PontryaginHomology.val h10)
  rw [pontryaginUnit_def, ← CategoryTheory.comp_apply,
    TauCeti.singularHomology₀Section_singularHomology₀ε, CategoryTheory.id_apply,
    PontryaginHomology.val_zero, map_zero] at hε
  exact hε
end BasicLof

section Functoriality
variable {k : Type u} [CommRing k]

/-- Homogeneous `k`-linear map on `⨁ n, PontryaginHomology k X n` induced by `f : X ⟶ Y`. -/
def pontryaginLinearMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (⨁ n : ℕ, PontryaginHomology k X n) →ₗ[k] ⨁ n : ℕ, PontryaginHomology k Y n :=
  DirectSum.lmap (PontryaginHomology.map (k := k) f)

/-- Explicit formula for `TopCat.pontryaginLinearMap` as `DirectSum.lmap`. -/
theorem pontryaginLinearMap_def {X Y : TopCat.{u}} (f : X ⟶ Y) :
    pontryaginLinearMap (k := k) f = DirectSum.lmap (PontryaginHomology.map (k := k) f) := rfl

/-- Evaluation of `TopCat.pontryaginLinearMap` on `pontryaginLof`. -/
@[simp, grind =] theorem pontryaginLinearMap_lof {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : PontryaginHomology k X n) :
    pontryaginLinearMap (k := k) f (pontryaginLof k X n a) =
      pontryaginLof k Y n (PontryaginHomology.map (k := k) f n a) := DirectSum.lmap_lof _ n a

/-- Degree-`n` component of `TopCat.pontryaginLinearMap f x`. -/
@[simp, grind =] theorem pontryaginLinearMap_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (x : ⨁ n : ℕ, PontryaginHomology k X n) (n : ℕ) :
    pontryaginLinearMap (k := k) f x n = PontryaginHomology.map (k := k) f n (x n) := rfl

/-- **Functorial graded `k`-algebra homomorphism**: `f : G ⟶ G'` `[IsMonHom f]` induces a unital
`k`-algebra homomorphism `H_•(G; k) →ₐ[k] H_•(G'; k)` acting as `Hₙ(f)` in each degree `n`. -/
def pontryaginAlgHom {G G' : TopCat.{u}} [MonObj G] [MonObj G'] (f : G ⟶ G') [IsMonHom f] :
    (⨁ n : ℕ, PontryaginHomology k G n) →ₐ[k] ⨁ n : ℕ, PontryaginHomology k G' n :=
  DirectSum.toAlgebra k (PontryaginHomology k G)
    (fun n ↦ (pontryaginLof k G' n).comp (PontryaginHomology.map (k := k) f n))
    (by
      rw [LinearMap.comp_apply, PontryaginHomology.gOne_one, PontryaginHomology.map_ofHomology,
        singularHomologyFunctor_map_pontryaginUnit, one_def])
    (fun {p q} a b ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        PontryaginHomology.gMul_mul, PontryaginHomology.map_ofHomology,
        pontryaginLof_mul_pontryaginLof, PontryaginHomology.val_map_apply,
        PontryaginHomology.val_map_apply, singularHomologyFunctor_map_pontryaginMul])

/-- The underlying `k`-linear map of `TopCat.pontryaginAlgHom f` is `TopCat.pontryaginLinearMap f`.
-/
theorem pontryaginAlgHom_toLinearMap {G G' : TopCat.{u}} [MonObj G] [MonObj G'] (f : G ⟶ G')
    [IsMonHom f] :
    (pontryaginAlgHom (k := k) f).toLinearMap = pontryaginLinearMap (k := k) f := by
  refine DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← pontryaginLof_def, pontryaginLinearMap_lof, pontryaginLof_def, DirectSum.lof_eq_of]
  change DirectSum.toAddMonoid
      (fun i ↦ ((pontryaginLof k G' i).comp (PontryaginHomology.map f i)).toAddMonoidHom)
      (DirectSum.of (PontryaginHomology k G) n a) =
    pontryaginLof k G' n (PontryaginHomology.map f n a)
  rw [DirectSum.toAddMonoid_of]; rfl

/-- Evaluation of `TopCat.pontryaginAlgHom` on `pontryaginLof`. -/
@[simp, grind =] theorem pontryaginAlgHom_lof {G G' : TopCat.{u}} [MonObj G] [MonObj G']
    (f : G ⟶ G') [IsMonHom f] (n : ℕ) (a : PontryaginHomology k G n) :
    pontryaginAlgHom (k := k) f (pontryaginLof k G n a) =
      pontryaginLof k G' n (PontryaginHomology.map (k := k) f n a) := by
  rw [← AlgHom.toLinearMap_apply, pontryaginAlgHom_toLinearMap, pontryaginLinearMap_lof]

/-- Degree-preserving component formula for `TopCat.pontryaginAlgHom`: `(f_* x)_n = H_n(f)(x_n)`. -/
@[simp, grind =] theorem pontryaginAlgHom_apply_deg {G G' : TopCat.{u}} [MonObj G] [MonObj G']
    (f : G ⟶ G') [IsMonHom f] (x : ⨁ n : ℕ, PontryaginHomology k G n) (n : ℕ) :
    pontryaginAlgHom (k := k) f x n = PontryaginHomology.map (k := k) f n (x n) := by
  rw [← AlgHom.toLinearMap_apply, pontryaginAlgHom_toLinearMap, pontryaginLinearMap_apply]

/-- Identity functoriality of `TopCat.pontryaginAlgHom`: `(𝟙 G)_* = id`. -/
@[simp, grind =] theorem pontryaginAlgHom_id (G : TopCat.{u}) [MonObj G] :
    pontryaginAlgHom (k := k) (𝟙 G) = AlgHom.id k (⨁ n : ℕ, PontryaginHomology k G n) :=
  DirectSum.algHom_ext k (PontryaginHomology k G) fun n a ↦ by
    rw [← DirectSum.lof_eq_of k, ← pontryaginLof_def, pontryaginAlgHom_lof,
      PontryaginHomology.map_id, LinearMap.id_apply, AlgHom.id_apply]

/-- Composition functoriality of `TopCat.pontryaginAlgHom`: `(f ≫ g)_* = g_* ∘ f_*`. -/
@[simp, grind =] theorem pontryaginAlgHom_comp {G G' G'' : TopCat.{u}} [MonObj G] [MonObj G']
    [MonObj G''] (f : G ⟶ G') (g : G' ⟶ G'') [IsMonHom f] [IsMonHom g] :
    pontryaginAlgHom (k := k) (f ≫ g) =
      (pontryaginAlgHom (k := k) g).comp (pontryaginAlgHom (k := k) f) :=
  DirectSum.algHom_ext k (PontryaginHomology k G) fun n a ↦ by
    rw [AlgHom.comp_apply, ← DirectSum.lof_eq_of k, ← pontryaginLof_def, pontryaginAlgHom_lof,
      pontryaginAlgHom_lof, pontryaginAlgHom_lof, PontryaginHomology.map_comp,
      LinearMap.comp_apply]

variable (k) in
/-- Unital `k`-algebra isomorphism between graded Pontryagin rings induced by `e : G ≅ G'` with
`[IsMonHom e.hom]`. -/
def pontryaginAlgEquivOfIso {G G' : TopCat.{u}} [MonObj G] [MonObj G']
    (e : G ≅ G') [IsMonHom e.hom] :
    (⨁ n : ℕ, PontryaginHomology k G n) ≃ₐ[k] ⨁ n : ℕ, PontryaginHomology k G' n :=
  AlgEquiv.ofAlgHom (pontryaginAlgHom (k := k) e.hom) (pontryaginAlgHom (k := k) e.inv)
    (DirectSum.algHom_ext k (PontryaginHomology k G') fun n a ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← DirectSum.lof_eq_of k, ← pontryaginLof_def,
        pontryaginAlgHom_lof, pontryaginAlgHom_lof,
        ← LinearMap.comp_apply (PontryaginHomology.map e.hom n),
        ← PontryaginHomology.map_comp, e.inv_hom_id, PontryaginHomology.map_id, LinearMap.id_apply])
    (DirectSum.algHom_ext k (PontryaginHomology k G) fun n a ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← DirectSum.lof_eq_of k, ← pontryaginLof_def,
        pontryaginAlgHom_lof, pontryaginAlgHom_lof,
        ← LinearMap.comp_apply (PontryaginHomology.map e.inv n),
        ← PontryaginHomology.map_comp, e.hom_inv_id, PontryaginHomology.map_id, LinearMap.id_apply])

/-- Forward evaluation of `TopCat.pontryaginAlgEquivOfIso`. -/
@[simp, grind =] theorem pontryaginAlgEquivOfIso_apply {G G' : TopCat.{u}} [MonObj G] [MonObj G']
    (e : G ≅ G') [IsMonHom e.hom] (x : ⨁ n : ℕ, PontryaginHomology k G n) :
    pontryaginAlgEquivOfIso k e x = pontryaginAlgHom (k := k) e.hom x := rfl

/-- Inverse evaluation of `TopCat.pontryaginAlgEquivOfIso`. -/
@[simp, grind =] theorem pontryaginAlgEquivOfIso_symm_apply {G G' : TopCat.{u}} [MonObj G]
    [MonObj G'] (e : G ≅ G') [IsMonHom e.hom] (y : ⨁ n : ℕ, PontryaginHomology k G' n) :
    (pontryaginAlgEquivOfIso k e).symm y = pontryaginAlgHom (k := k) e.inv y := rfl
end Functoriality

end AlgebraAPI

section KoszulCommutativity
variable {k : Type u} [CommRing k] {G : TopCat.{u}} [MonObj G] [IsCommMonObj G]

/-- **Koszul graded commutativity of the Pontryagin ring**:
`ι_p(a) * ι_q(b) = (-1)^(p * q) • (ι_q(b) * ι_p(a))` for `[IsCommMonObj G]`. -/
theorem pontryaginLof_mul_comm (p q : ℕ) (a : PontryaginHomology k G p)
    (b : PontryaginHomology k G q) :
    pontryaginLof k G p a * pontryaginLof k G q b =
      ((-1 : ℤ) ^ (p * q)) • (pontryaginLof k G q b * pontryaginLof k G p a) := by
  rw [pontryaginLof_mul_pontryaginLof, pontryaginLof_mul_pontryaginLof,
    pontryaginMul_comm p q (p + q) rfl a.val b.val, PontryaginHomology.ofHomology_zsmul,
    map_zsmul, pontryaginLof_ofHomology_pontryaginMul]

/-- Every homogeneous class of even degree `p` commutes with every element of `H_•(G; k)`. -/
theorem mul_comm_of_even {p : ℕ} (hp : Even p) (a : PontryaginHomology k G p)
    (x : ⨁ n : ℕ, PontryaginHomology k G n) :
    Commute (pontryaginLof k G p a) x := by
  change pontryaginLof k G p a * x = x * pontryaginLof k G p a
  induction x using DirectSum.induction_on with
  | zero => simp
  | of q b =>
    rw [← DirectSum.lof_eq_of k, ← pontryaginLof_def, pontryaginLof_mul_comm,
      Even.neg_one_pow (hp.mul_right q), one_smul]
  | add y z ihy ihz => rw [mul_add, add_mul, ihy, ihz]

/-- Every homogeneous class of even degree lies in the center of the Pontryagin `k`-algebra. -/
theorem pontryaginLof_mem_center_of_even {p : ℕ} (hp : Even p) (a : PontryaginHomology k G p) :
    pontryaginLof k G p a ∈ Subalgebra.center k (⨁ n : ℕ, PontryaginHomology k G n) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ (mul_comm_of_even hp a x).symm

/-- **Unconditional degree-`1` square-zero law**: `(ι₁(x)) ^ 2 = 0` over any `CommRing k`. -/
@[simp, grind =] theorem pontryaginLof_one_sq (x : PontryaginHomology k G 1) :
    pontryaginLof k G 1 x ^ 2 = 0 := by
  rw [sq, pontryaginLof_mul_pontryaginLof, pontryaginMul_self_eq_zero,
    PontryaginHomology.ofHomology_zero, map_zero]

/-- Multiplicative form of `TopCat.pontryaginLof_one_sq`: `ι₁(x) * ι₁(x) = 0`. -/
@[grind =] theorem pontryaginLof_one_mul_self (x : PontryaginHomology k G 1) :
    pontryaginLof k G 1 x * pontryaginLof k G 1 x = 0 := by
  rw [← sq, pontryaginLof_one_sq]

/-- **Odd-degree `2`-torsion square**: `2 • (ι_{2m+1}(y)) ^ 2 = 0` in the Pontryagin ring. -/
theorem two_nsmul_pontryaginLof_odd_sq (m : ℕ) (y : PontryaginHomology k G (2 * m + 1)) :
    2 • (pontryaginLof k G (2 * m + 1) y ^ 2) = 0 := by
  have hodd : Odd ((2 * m + 1) * (2 * m + 1)) := (odd_two_mul_add_one m).mul (odd_two_mul_add_one m)
  have hneg : pontryaginLof k G (2 * m + 1) y * pontryaginLof k G (2 * m + 1) y =
      -(pontryaginLof k G (2 * m + 1) y * pontryaginLof k G (2 * m + 1) y) := by
    conv_lhs =>
      rw [pontryaginLof_mul_comm (2 * m + 1) (2 * m + 1) y y, Odd.neg_one_pow hodd, neg_one_zsmul]
  rwa [two_nsmul, sq, add_eq_zero_iff_eq_neg]

/-- When `H_{4m+2}(G; k)` has no nontrivial `2`-torsion, `(ι_{2m+1}(y)) ^ 2 = 0`. -/
theorem pontryaginLof_odd_sq_eq_zero_of_eq_zero_of_two_nsmul (m : ℕ)
    (h2 : ∀ z : ((singularHomologyFunctor (ModuleCat.{u} k) (4 * m + 2)).obj (𝟙_ _)).obj G,
      2 • z = 0 → z = 0)
    (y : PontryaginHomology k G (2 * m + 1)) :
    pontryaginLof k G (2 * m + 1) y ^ 2 = 0 := by
  have hdeg : (2 * m + 1) + (2 * m + 1) = 4 * m + 2 := by omega
  have hsq : pontryaginLof k G (2 * m + 1) y ^ 2 =
      pontryaginLof k G (4 * m + 2)
        (.ofHomology (pontryaginMul k G (2 * m + 1) (2 * m + 1) (4 * m + 2) hdeg y.val y.val)) := by
    rw [sq, pontryaginLof_mul_pontryaginLof, pontryaginLof_ofHomology_pontryaginMul hdeg]
  have h2z := two_nsmul_pontryaginLof_odd_sq m y
  rw [hsq, ← map_nsmul, ← PontryaginHomology.ofHomology_nsmul, pontryaginLof_eq_zero_iff] at h2z
  rw [hsq, h2 _ (congrArg PontryaginHomology.val h2z), PontryaginHomology.ofHomology_zero, map_zero]

/-- Whenever `IsUnit (2 : k)`, every odd-degree class satisfies `(ι_{2m+1}(y)) ^ 2 = 0`. -/
theorem pontryaginLof_odd_sq_eq_zero_of_isUnit_two (h2 : IsUnit (2 : k)) (m : ℕ)
    (y : PontryaginHomology k G (2 * m + 1)) :
    pontryaginLof k G (2 * m + 1) y ^ 2 = 0 := by
  refine pontryaginLof_odd_sq_eq_zero_of_eq_zero_of_two_nsmul m (fun z hz ↦ ?_) y
  obtain ⟨u, hu⟩ := h2
  have hsmul : (2 : k) • z = 0 := by rwa [ofNat_smul_eq_nsmul]
  calc
    z = (1 : k) • z := (one_smul k z).symm
    _ = (↑u⁻¹ * (u : k)) • z := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : k) • ((2 : k) • z) := by rw [hu, mul_smul]
    _ = 0 := by rw [hsmul, smul_zero]
end KoszulCommutativity

section ExteriorHomomorphism
variable (k : Type u) [CommRing k] (G : TopCat.{u}) [MonObj G] [IsCommMonObj G]

/-- **Universal exterior-algebra homomorphism** `Φ_G : ⋀_k H₁(G; k) →ₐ[k] H_•(G; k)`. -/
def pontryaginExteriorAlgHom :
    ExteriorAlgebra k (PontryaginHomology k G 1) →ₐ[k] ⨁ n : ℕ, PontryaginHomology k G n :=
  ExteriorAlgebra.lift k ⟨pontryaginLof k G 1, pontryaginLof_one_mul_self⟩

/-- Explicit definition of `TopCat.pontryaginExteriorAlgHom` via `ExteriorAlgebra.lift`. -/
theorem pontryaginExteriorAlgHom_def :
    pontryaginExteriorAlgHom k G =
      ExteriorAlgebra.lift k ⟨pontryaginLof k G 1, pontryaginLof_one_mul_self⟩ := rfl

variable {k G}

/-- Evaluation of `TopCat.pontryaginExteriorAlgHom` on `ExteriorAlgebra.ι`. -/
@[simp, grind =] theorem pontryaginExteriorAlgHom_ι (x : PontryaginHomology k G 1) :
    pontryaginExteriorAlgHom k G (ExteriorAlgebra.ι k x) = pontryaginLof k G 1 x :=
  ExteriorAlgebra.lift_ι_apply k (pontryaginLof k G 1) pontryaginLof_one_mul_self x

/-- Uniqueness in the universal property of `TopCat.pontryaginExteriorAlgHom`. -/
theorem pontryaginExteriorAlgHom_unique
    (Φ : ExteriorAlgebra k (PontryaginHomology k G 1) →ₐ[k] ⨁ n : ℕ, PontryaginHomology k G n) :
    Φ.toLinearMap.comp (ExteriorAlgebra.ι k) = pontryaginLof k G 1 ↔
      Φ = pontryaginExteriorAlgHom k G :=
  ExteriorAlgebra.lift_unique k (pontryaginLof k G 1) pontryaginLof_one_mul_self Φ

/-- On `ExteriorAlgebra.ιMulti`, `TopCat.pontryaginExteriorAlgHom` agrees with
`TopCat.pontryaginMultilinear`. -/
@[simp, grind =] theorem pontryaginExteriorAlgHom_ιMulti (n : ℕ)
    (v : Fin n → PontryaginHomology k G 1) :
    pontryaginExteriorAlgHom k G (ExteriorAlgebra.ιMulti k n v) =
      pontryaginLof k G n (.ofHomology (pontryaginMultilinear k G n (fun i ↦ (v i).val))) := by
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, pontryaginMultilinear_zero_apply,
      ← pontryaginUnit_def, one_def]
  | succ n ih =>
    have htail : (fun i : Fin n ↦ (Matrix.vecTail v i).val) =
        Fin.tail (fun i : Fin (n + 1) ↦ (v i).val) := rfl
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, pontryaginExteriorAlgHom_ι, ih,
      pontryaginLof_mul_pontryaginLof, htail,
      ← pontryaginLof_ofHomology_pontryaginMul (Nat.add_comm 1 n)]
    exact congrArg (pontryaginLof k G (n + 1)) (PontryaginHomology.ext
      (pontryaginMultilinear_succ_apply (fun i : Fin (n + 1) ↦ (v i).val)).symm)

/-- Restriction of `TopCat.pontryaginExteriorAlgHom` to `⋀[k]^n (PontryaginHomology k G 1)` agrees
with `TopCat.pontryaginExteriorPower`. -/
theorem pontryaginExteriorAlgHom_coe_exteriorPower (n : ℕ)
    (w : ⋀[k]^n (PontryaginHomology k G 1)) :
    pontryaginExteriorAlgHom k G (w : ExteriorAlgebra k (PontryaginHomology k G 1)) =
      pontryaginLof k G n (.ofHomology (pontryaginExteriorPower k G n
        ((PontryaginHomology.linearEquiv k G 1).exteriorPower n w))) := by
  let lhs : ⋀[k]^n (PontryaginHomology k G 1) →ₗ[k] ⨁ m : ℕ, PontryaginHomology k G m :=
    (pontryaginExteriorAlgHom k G).toLinearMap.comp (⋀[k]^n (PontryaginHomology k G 1)).subtype
  let rhs : ⋀[k]^n (PontryaginHomology k G 1) →ₗ[k] ⨁ m : ℕ, PontryaginHomology k G m :=
    (pontryaginLof k G n).comp ((PontryaginHomology.linearEquiv k G n).symm.toLinearMap.comp
      ((pontryaginExteriorPower k G n).comp
        ((PontryaginHomology.linearEquiv k G 1).exteriorPower n).toLinearMap))
  suffices lhs = rhs from LinearMap.congr_fun this w
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [lhs, rhs, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe, AlgHom.toLinearMap_apply,
    pontryaginExteriorAlgHom_ιMulti, LinearEquiv.coe_coe, LinearEquiv.exteriorPower_apply_ιMulti,
    pontryaginExteriorPower_ιMulti, Function.comp_def, PontryaginHomology.linearEquiv_apply,
    PontryaginHomology.linearEquiv_symm_apply]

/-- **Naturality of `TopCat.pontryaginExteriorAlgHom`** with respect to `f : G ⟶ G'`
`[IsMonHom f]`. -/
theorem pontryaginExteriorAlgHom_naturality {G' : TopCat.{u}} [MonObj G'] [IsCommMonObj G']
    (f : G ⟶ G') [IsMonHom f] :
    (pontryaginAlgHom (k := k) f).comp (pontryaginExteriorAlgHom k G) =
      (pontryaginExteriorAlgHom k G').comp
        (ExteriorAlgebra.map (PontryaginHomology.map (k := k) f 1)) := by
  ext x; simp

/-- Elementwise naturality of `TopCat.pontryaginExteriorAlgHom`. -/
@[simp, grind =] theorem pontryaginExteriorAlgHom_naturality_apply {G' : TopCat.{u}} [MonObj G']
    [IsCommMonObj G'] (f : G ⟶ G') [IsMonHom f]
    (z : ExteriorAlgebra k (PontryaginHomology k G 1)) :
    pontryaginAlgHom (k := k) f (pontryaginExteriorAlgHom k G z) =
      pontryaginExteriorAlgHom k G' (ExteriorAlgebra.map (PontryaginHomology.map (k := k) f 1) z) :=
  AlgHom.congr_fun (pontryaginExteriorAlgHom_naturality f) z
end ExteriorHomomorphism

end TopCat

namespace TauCeti

open _root_.TopCat

section TorusAlgebra
variable (k : Type u) [CommRing k] (G : TopCat.{u}) [MonObj G] [IsCommMonObj G]

/-- Under `DirectSum.decomposeAlgEquiv`, `TopCat.pontryaginExteriorAlgHom` acts as `DirectSum.lmap`
of the degreewise Pontryagin exterior power maps. -/
theorem pontryaginExteriorAlgHom_eq_lmap_comp_decompose :
    (pontryaginExteriorAlgHom k G).toLinearMap =
      (DirectSum.lmap fun n : ℕ ↦
          (PontryaginHomology.linearEquiv k G n).symm.toLinearMap ∘ₗ
            pontryaginExteriorPower k G n ∘ₗ
              ((PontryaginHomology.linearEquiv k G 1).exteriorPower n).toLinearMap) ∘ₗ
        (DirectSum.decomposeAlgEquiv
          (fun n : ℕ ↦ ⋀[k]^n (PontryaginHomology k G 1))).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  let e := DirectSum.decomposeAlgEquiv (fun n : ℕ ↦ ⋀[k]^n (PontryaginHomology k G 1))
  obtain ⟨x, rfl⟩ := e.symm.surjective z
  change pontryaginExteriorAlgHom k G (e.symm x) =
    (DirectSum.lmap fun n : ℕ ↦
        (PontryaginHomology.linearEquiv k G n).symm.toLinearMap ∘ₗ
          pontryaginExteriorPower k G n ∘ₗ
            ((PontryaginHomology.linearEquiv k G 1).exteriorPower n).toLinearMap) (e (e.symm x))
  rw [e.apply_symm_apply]
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n w =>
    have hsymm : e.symm (DirectSum.of (fun m : ℕ ↦ ⋀[k]^m (PontryaginHomology k G 1)) n w) =
        (w : ExteriorAlgebra k (PontryaginHomology k G 1)) := by simp [e]
    rw [hsymm, pontryaginExteriorAlgHom_coe_exteriorPower, DirectSum.lmap_of]; rfl
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

/-- `TopCat.pontryaginExteriorAlgHom k G` is bijective iff every `pontryaginExteriorPower k G n` is
bijective. -/
theorem bijective_pontryaginExteriorAlgHom_iff :
    Function.Bijective (pontryaginExteriorAlgHom k G) ↔
      ∀ n : ℕ, Function.Bijective (pontryaginExteriorPower k G n) := by
  let f : ∀ n : ℕ, ⋀[k]^n (PontryaginHomology k G 1) →ₗ[k] PontryaginHomology k G n :=
    fun n ↦ (PontryaginHomology.linearEquiv k G n).symm.toLinearMap ∘ₗ
      pontryaginExteriorPower k G n ∘ₗ
        ((PontryaginHomology.linearEquiv k G 1).exteriorPower n).toLinearMap
  have hcoe : (pontryaginExteriorAlgHom k G :
      ExteriorAlgebra k (PontryaginHomology k G 1) → ⨁ n : ℕ, PontryaginHomology k G n) =
      ⇑(DirectSum.lmap f) ∘
        ⇑(DirectSum.decomposeAlgEquiv (fun n : ℕ ↦ ⋀[k]^n (PontryaginHomology k G 1))) :=
    funext fun z ↦ LinearMap.congr_fun (pontryaginExteriorAlgHom_eq_lmap_comp_decompose k G) z
  rw [hcoe, (DirectSum.decomposeAlgEquiv
    (fun n : ℕ ↦ ⋀[k]^n (PontryaginHomology k G 1))).bijective.of_comp_iff, Function.Bijective,
    DirectSum.lmap_injective, DirectSum.lmap_surjective, ← forall_and]
  refine forall_congr' fun n ↦ ?_
  change Function.Bijective (f n) ↔ Function.Bijective (pontryaginExteriorPower k G n)
  have hf : (f n : ⋀[k]^n (PontryaginHomology k G 1) → PontryaginHomology k G n) =
      ⇑(PontryaginHomology.linearEquiv k G n).symm ∘ ⇑(pontryaginExteriorPower k G n) ∘
        ⇑((PontryaginHomology.linearEquiv k G 1).exteriorPower n) := rfl
  rw [hf, (PontryaginHomology.linearEquiv k G n).symm.bijective.of_comp_iff',
    ((PontryaginHomology.linearEquiv k G 1).exteriorPower n).bijective.of_comp_iff]

/-- **Bijectivity of `TopCat.pontryaginExteriorAlgHom` on a finite torus** `T^ι`. -/
theorem bijective_pontryaginExteriorAlgHom_torus (ι : Type u) [Finite ι] :
    Function.Bijective (pontryaginExteriorAlgHom k (TopCat.of (ι → ULift.{u} Circle))) :=
  (bijective_pontryaginExteriorAlgHom_iff k (TopCat.of (ι → ULift.{u} Circle))).2
    (bijective_pontryaginExteriorPower_torus k ι)

/-- **Exterior-algebra isomorphism for the Pontryagin ring of a torus**:
`⋀_k H₁(T^ι; k) ≃ₐ[k] H_•(T^ι; k)` for `T^ι = TopCat.of (ι → ULift.{u} Circle)` (`[Finite ι]`). -/
def torusPontryaginAlgEquiv (ι : Type u) [Finite ι] :
    ExteriorAlgebra k (PontryaginHomology k (TopCat.of (ι → ULift.{u} Circle)) 1) ≃ₐ[k]
      ⨁ n : ℕ, PontryaginHomology k (TopCat.of (ι → ULift.{u} Circle)) n :=
  AlgEquiv.ofBijective
    (pontryaginExteriorAlgHom k (TopCat.of (ι → ULift.{u} Circle)))
    (bijective_pontryaginExteriorAlgHom_torus k ι)

/-- Forward evaluation of `TauCeti.torusPontryaginAlgEquiv`. -/
@[simp, grind =] theorem torusPontryaginAlgEquiv_apply (ι : Type u) [Finite ι]
    (z : ExteriorAlgebra k (PontryaginHomology k (TopCat.of (ι → ULift.{u} Circle)) 1)) :
    torusPontryaginAlgEquiv k ι z =
      pontryaginExteriorAlgHom k (TopCat.of (ι → ULift.{u} Circle)) z := rfl

/-- Evaluation of `TauCeti.torusPontryaginAlgEquiv` on `ExteriorAlgebra.ι`. -/
@[grind =] theorem torusPontryaginAlgEquiv_ι (ι : Type u) [Finite ι]
    (x : PontryaginHomology k (TopCat.of (ι → ULift.{u} Circle)) 1) :
    torusPontryaginAlgEquiv k ι (ExteriorAlgebra.ι k x) =
      pontryaginLof k (TopCat.of (ι → ULift.{u} Circle)) 1 x := pontryaginExteriorAlgHom_ι x

/-- Evaluation of `(TauCeti.torusPontryaginAlgEquiv k ι).symm` on degree-`1` homology classes. -/
@[simp, grind =] theorem torusPontryaginAlgEquiv_symm_lof_one (ι : Type u) [Finite ι]
    (x : PontryaginHomology k (TopCat.of (ι → ULift.{u} Circle)) 1) :
    (torusPontryaginAlgEquiv k ι).symm
        (pontryaginLof k (TopCat.of (ι → ULift.{u} Circle)) 1 x) = ExteriorAlgebra.ι k x :=
  (torusPontryaginAlgEquiv k ι).injective (by simp)
end TorusAlgebra

end TauCeti

end
end
