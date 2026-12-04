module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Augmented Hecke Algebras, Fiber-Product Congruences, and Symmetric Gorenstein Duality

Under standard Lean axioms, this module develops the algebraic theory of augmented commutative
Hecke algebras, Wiles's $\eta$-ideal and cohomological congruence quotients, Ribet–Wiles fiber
product congruence rings, and finite free symmetric Gorenstein algebras (including Wiles's
rank-$1$ annihilator and principal $\eta$-ideal theorem), together with unconditional split,
integral, and $p$-adic fiber-product realizations.

## Canonical references

- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476 (§4–7).
- A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141,
  443–551 (Appendix: Gorenstein rings and congruence ideals).
- F. Diamond and J. Im (1995), *Modular forms and modular curves*, CMS Conf. Proc. 17, 39–133
  (§9–12: Gorenstein Hecke algebras and congruence modules).

## Main declarations

- **Augmented Hecke algebras and Wiles's $\eta$-ideal**:
  `AugmentedAlgebra`, `AugmentedAlgebra.augIdeal`, `AugmentedAlgebra.augSplittingEquiv`,
  `AugmentedAlgebra.augAnnihilator`, `AugmentedAlgebra.etaIdeal`,
  `AugmentedAlgebra.CongruenceQuotient`, `AugmentedAlgebra.etaIdeal_eq_top_iff`.
- **Split Hecke pairs and the Ribet–Wiles congruence ring isomorphism**:
  `SplitHeckePair`, `SplitHeckePair.leftPureIdeal`, `SplitHeckePair.rightPureIdeal`,
  `SplitHeckePair.congruenceRingEquiv`,
  `SplitHeckePair.surjective_prodHom_iff_leftPureIdeal_eq_top`,
  `SplitHeckePair.ker_projRight_eq_augAnnihilator_iff`,
  `SplitHeckePair.leftPureIdeal_eq_etaIdeal_of_annihilator_eq_bot`,
  `SplitHeckePair.congruenceQuotientRingEquiv`,
  `SplitHeckePair.etaIdeal_ne_top_iff_not_surjective_prodHom`.
- **Symmetric Gorenstein algebras and Wiles's principal $\eta$-ideal theorem**:
  `SymmetricGorensteinAlgebra`, `SymmetricGorensteinAlgebra.pairing_symm`,
  `SymmetricGorensteinAlgebra.dualLinearEquiv`,
  `SymmetricGorensteinAlgebra.exists_cyclic_dual_generator`,
  `SymmetricGorensteinAlgebra.dualGen`, `SymmetricGorensteinAlgebra.augAnnihilatorEquiv`,
  `SymmetricGorensteinAlgebra.augAnnihilator_eq_span_dualGen`,
  `SymmetricGorensteinAlgebra.gorenstein_dual_generator_eta`.
- **Concrete classical witnesses (split products and rank-`2` congruence fiber products)**:
  `splitAugmentedAlgebra`, `splitProdHeckePair`, `splitGorensteinAlgebra`,
  `etaIdeal_splitAugmentedAlgebra`, `congruenceSubalgebra`, `congruenceLinearEquiv`,
  `congruenceBasis`, `congruenceAugmentedAlgebra`, `congruenceHeckePair`,
  `congruenceGorensteinAlgebra`, `dualGen_congruenceGorensteinAlgebra`,
  `etaIdeal_congruenceAugmentedAlgebra`, `congruenceQuotientIntEquivZMod`,
  `congruenceQuotientPadicEquivZMod`.
-/

@[expose] public section

namespace ModularityLifting.IharaCongruence.GorensteinAlgebra

/-! ### 1. Augmented Commutative Hecke Algebras, Wiles's $\eta$-Ideal, and Congruence Quotients -/

/-- A commutative `O`-algebra `T` equipped with an `O`-algebra augmentation `aug : T →ₐ[O] O`
(satisfying `aug (algebraMap O T r) = r` for all `r : O`). -/
@[ext]
structure AugmentedAlgebra (O T : Type*) [CommRing O] [CommRing T] [Algebra O T] where
  /-- The `O`-algebra augmentation homomorphism `π : T →ₐ[O] O`. -/
  aug : T →ₐ[O] O

namespace AugmentedAlgebra

variable {O T : Type*} [CommRing O] [CommRing T] [Algebra O T]
variable (A : AugmentedAlgebra O T)

/-- An `O`-algebra augmentation retracts `algebraMap O T`. -/
theorem aug_algebraMap (r : O) : A.aug (algebraMap O T r) = r :=
  A.aug.commutes r

/-- Every `O`-algebra augmentation `π : T →ₐ[O] O` is surjective. -/
theorem aug_surjective : Function.Surjective A.aug :=
  fun r ↦ ⟨algebraMap O T r, A.aug_algebraMap r⟩

/-- The augmentation ideal `I_π = ker π` of an augmented `O`-algebra. -/
def augIdeal : Ideal T :=
  RingHom.ker A.aug.toRingHom

/-- Membership in `augIdeal` is vanishing under the augmentation `aug`. -/
@[simp]
theorem mem_augIdeal_iff {t : T} : t ∈ A.augIdeal ↔ A.aug t = 0 :=
  Iff.rfl

/-- Subtracting the scalar lift of `aug t` projects any `t : T` into `augIdeal`. -/
theorem sub_algebraMap_aug_mem_augIdeal (t : T) :
    t - algebraMap O T (A.aug t) ∈ A.augIdeal := by
  rw [mem_augIdeal_iff, map_sub, aug_algebraMap, sub_self]

/-- Canonical augmentation decomposition `t = algebraMap O T (π t) + (t - algebraMap O T (π t))`. -/
theorem eq_algebraMap_aug_add_sub (t : T) :
    t = algebraMap O T (A.aug t) + (t - algebraMap O T (A.aug t)) := by
  abel

/-- Canonical `O`-linear splitting `T ≃ₗ[O] O × I_π` induced by the augmentation `π`. -/
def augSplittingEquiv : T ≃ₗ[O] O × A.augIdeal where
  toFun t := (A.aug t, ⟨t - algebraMap O T (A.aug t), A.sub_algebraMap_aug_mem_augIdeal t⟩)
  map_add' x y := by
    refine Prod.ext (map_add A.aug x y) (Subtype.ext ?_)
    dsimp only [Prod.snd_add, Submodule.coe_add]
    rw [map_add, map_add]
    abel
  map_smul' r x := by
    refine Prod.ext (A.aug.toLinearMap.map_smul r x) (Subtype.ext ?_)
    dsimp only [Prod.smul_snd, RingHom.id_apply]
    rw [Submodule.coe_smul_of_tower, Algebra.smul_def, Algebra.smul_def, map_mul,
      aug_algebraMap, map_mul]
    ring
  invFun p := algebraMap O T p.1 + p.2.1
  left_inv t := by
    dsimp only
    abel
  right_inv p := by
    rcases p with ⟨r, ⟨x, hx⟩⟩
    have hx0 : A.aug x = 0 := hx
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only
      rw [map_add, aug_algebraMap, hx0, add_zero]
    · dsimp only
      rw [map_add, aug_algebraMap, hx0, add_zero]
      abel

/-- First projection of `augSplittingEquiv` recovers the augmentation `aug`. -/
@[simp]
theorem augSplittingEquiv_apply_fst (t : T) : (A.augSplittingEquiv t).1 = A.aug t :=
  rfl

/-- Second projection of `augSplittingEquiv` is `t - algebraMap O T (aug t)`. -/
@[simp]
theorem augSplittingEquiv_apply_snd_coe (t : T) :
    ((A.augSplittingEquiv t).2 : T) = t - algebraMap O T (A.aug t) :=
  rfl

/-- Inverse of `augSplittingEquiv` sums `algebraMap O T r` with the augmentation-ideal element. -/
@[simp]
theorem augSplittingEquiv_symm_apply (p : O × A.augIdeal) :
    A.augSplittingEquiv.symm p = algebraMap O T p.1 + p.2.1 :=
  rfl

/-- The annihilator ideal `Ann_T(I_π)` of the augmentation ideal inside `T`. -/
def augAnnihilator : Ideal T :=
  (A.augIdeal : Submodule T T).annihilator

/-- Membership characterization of `augAnnihilator`. -/
@[simp]
theorem mem_augAnnihilator_iff {t : T} :
    t ∈ A.augAnnihilator ↔ ∀ x ∈ A.augIdeal, t * x = 0 :=
  Submodule.mem_annihilator

/-- An element `t : T` annihilates `ker π` if and only if `T` acts on `t` via `π`. -/
theorem mem_augAnnihilator_iff_forall_mul_eq (t : T) :
    t ∈ A.augAnnihilator ↔ ∀ x : T, t * x = A.aug x • t := by
  rw [mem_augAnnihilator_iff]
  constructor
  · intro ht x
    have hx : t * (x - algebraMap O T (A.aug x)) = 0 :=
      ht (x - algebraMap O T (A.aug x)) (A.sub_algebraMap_aug_mem_augIdeal x)
    rw [mul_sub, sub_eq_zero] at hx
    rw [hx, Algebra.smul_def, mul_comm]
  · intro ht x hx
    have hx0 : A.aug x = 0 := hx
    rw [ht x, hx0, zero_smul]

/-- Wiles's $\eta$-ideal `η_π = π(Ann_T(ker π)) ⊆ O` attached to an augmented `O`-algebra. -/
def etaIdeal : Ideal O :=
  Ideal.map A.aug.toRingHom A.augAnnihilator

/-- Because `aug` retracts `algebraMap O T`, `etaIdeal` is the direct image of `augAnnihilator`. -/
theorem mem_etaIdeal_iff (r : O) :
    r ∈ A.etaIdeal ↔ ∃ t ∈ A.augAnnihilator, A.aug t = r := by
  constructor
  · intro hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · exact ⟨0, A.augAnnihilator.zero_mem, map_zero A.aug⟩
    · rintro _ _ _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
      exact ⟨t₁ + t₂, A.augAnnihilator.add_mem ht₁ ht₂, map_add A.aug t₁ t₂⟩
    · rintro c _ _ ⟨t, ht, rfl⟩
      refine ⟨algebraMap O T c * t, A.augAnnihilator.mul_mem_left _ ht, ?_⟩
      rw [map_mul, aug_algebraMap, smul_eq_mul]
  · rintro ⟨t, ht, rfl⟩
    exact Ideal.mem_map_of_mem A.aug.toRingHom ht

/-- Wiles's cohomological congruence module (and ring) `O ⧸ η_π`. -/
abbrev CongruenceQuotient : Type _ :=
  O ⧸ A.etaIdeal

/-- `etaIdeal = ⊤` if and only if `Ann_T(ker π)` contains an element augmenting to `1`. -/
theorem etaIdeal_eq_top_iff :
    A.etaIdeal = ⊤ ↔ ∃ e ∈ A.augAnnihilator, A.aug e = 1 := by
  rw [Ideal.eq_top_iff_one, mem_etaIdeal_iff]

/-- The congruence quotient vanishes (`Subsingleton`) if and only if `etaIdeal = ⊤`. -/
theorem subsingleton_congruenceQuotient_iff :
    Subsingleton A.CongruenceQuotient ↔ A.etaIdeal = ⊤ :=
  Ideal.Quotient.subsingleton_iff

/-- The congruence quotient is nontrivial if and only if `etaIdeal ≠ ⊤`. -/
theorem nontrivial_congruenceQuotient_iff :
    Nontrivial A.CongruenceQuotient ↔ A.etaIdeal ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff

end AugmentedAlgebra

/-! ### 2. Split Hecke Pairs and the Ribet–Wiles Fiber-Product Congruence Isomorphism -/

/-- A pair of surjective `O`-algebra projections `projLeft : T →ₐ[O] A` and
`projRight : T →ₐ[O] B` whose product `T →ₐ[O] A × B` is injective, modeling the generic-fiber
splitting `T ⊗ K ≅ (A ⊗ K) × (B ⊗ K)` of a reduced Hecke algebra into target and complement
components (Ribet 1990, §5, and Wiles 1995, Appendix). -/
structure SplitHeckePair (O T A B : Type*) [CommRing O] [CommRing T] [CommRing A] [CommRing B]
    [Algebra O T] [Algebra O A] [Algebra O B] where
  /-- Left component projection `p_A : T →ₐ[O] A`. -/
  projLeft : T →ₐ[O] A
  /-- Right component projection `p_B : T →ₐ[O] B`. -/
  projRight : T →ₐ[O] B
  /-- Surjectivity of `projLeft`. -/
  surjective_projLeft : Function.Surjective projLeft
  /-- Surjectivity of `projRight`. -/
  surjective_projRight : Function.Surjective projRight
  /-- Injectivity of the combined map `(projLeft, projRight) : T →ₐ[O] A × B`. -/
  injective_prod : Function.Injective (AlgHom.prod projLeft projRight)

namespace SplitHeckePair

section General

variable {O T A B : Type*} [CommRing O] [CommRing T] [CommRing A] [CommRing B]
variable [Algebra O T] [Algebra O A] [Algebra O B]
variable (S : SplitHeckePair O T A B)

/-- The injective `O`-algebra embedding `(p_A, p_B) : T →ₐ[O] A × B`. -/
def prodHom : T →ₐ[O] A × B :=
  AlgHom.prod S.projLeft S.projRight

/-- Evaluation of `prodHom` into `A × B`. -/
@[simp]
theorem prodHom_apply (t : T) : S.prodHom t = (S.projLeft t, S.projRight t) :=
  rfl

/-- Injectivity of `prodHom` is equivalent to `ker p_A ⊓ ker p_B = ⊥`. -/
theorem ker_projLeft_inf_ker_projRight :
    RingHom.ker S.projLeft.toRingHom ⊓ RingHom.ker S.projRight.toRingHom = ⊥ := by
  rw [eq_bot_iff]
  rintro t ⟨htL, htR⟩
  have htL' : S.projLeft t = 0 := htL
  have htR' : S.projRight t = 0 := htR
  apply S.injective_prod
  change (S.projLeft t, S.projRight t) = (S.projLeft 0, S.projRight 0)
  rw [htL', htR', map_zero, map_zero]

/-- The pure-left ideal `J_A = {a ∈ A | (a, 0) ∈ range(p_A, p_B)}`. -/
def leftPureIdeal : Ideal A where
  carrier := {a : A | (a, (0 : B)) ∈ Set.range S.prodHom}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a₁ a₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine ⟨t₁ + t₂, ?_⟩
    rw [map_add, ht₁, ht₂, Prod.mk_add_mk, add_zero]
  smul_mem' := by
    rintro c a ⟨t, ht⟩
    obtain ⟨u, rfl⟩ := S.surjective_projLeft c
    have htL : S.projLeft t = a := congrArg Prod.fst ht
    have htR : S.projRight t = 0 := congrArg Prod.snd ht
    refine ⟨u * t, ?_⟩
    rw [prodHom_apply, map_mul, map_mul, htL, htR, mul_zero, smul_eq_mul]

/-- Membership characterization of `leftPureIdeal`. -/
@[simp]
theorem mem_leftPureIdeal_iff (a : A) :
    a ∈ S.leftPureIdeal ↔ (a, (0 : B)) ∈ Set.range S.prodHom :=
  Iff.rfl

/-- `leftPureIdeal` equals `p_A(ker p_B)`. -/
theorem leftPureIdeal_eq_map_ker :
    S.leftPureIdeal = Ideal.map S.projLeft.toRingHom (RingHom.ker S.projRight.toRingHom) := by
  ext a
  rw [mem_leftPureIdeal_iff]
  constructor
  · rintro ⟨t, ht⟩
    have htL : S.projLeft t = a := congrArg Prod.fst ht
    have htR : t ∈ RingHom.ker S.projRight.toRingHom := congrArg Prod.snd ht
    rw [← htL]
    exact Ideal.mem_map_of_mem S.projLeft.toRingHom htR
  · intro ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨t, htR, rfl⟩
      have htR' : S.projRight t = 0 := htR
      refine ⟨t, ?_⟩
      rw [prodHom_apply, htR']
      rfl
    · exact S.leftPureIdeal.zero_mem
    · intro x y _ _ hx hy
      exact S.leftPureIdeal.add_mem hx hy
    · intro c x _ hx
      exact S.leftPureIdeal.smul_mem c hx

/-- The pure-right ideal `J_B = {b ∈ B | (0, b) ∈ range(p_A, p_B)}`. -/
def rightPureIdeal : Ideal B where
  carrier := {b : B | ((0 : A), b) ∈ Set.range S.prodHom}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro b₁ b₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine ⟨t₁ + t₂, ?_⟩
    rw [map_add, ht₁, ht₂, Prod.mk_add_mk, add_zero]
  smul_mem' := by
    rintro c b ⟨t, ht⟩
    obtain ⟨u, rfl⟩ := S.surjective_projRight c
    have htL : S.projLeft t = 0 := congrArg Prod.fst ht
    have htR : S.projRight t = b := congrArg Prod.snd ht
    refine ⟨u * t, ?_⟩
    rw [prodHom_apply, map_mul, map_mul, htL, htR, mul_zero, smul_eq_mul]

/-- Membership characterization of `rightPureIdeal`. -/
@[simp]
theorem mem_rightPureIdeal_iff (b : B) :
    b ∈ S.rightPureIdeal ↔ ((0 : A), b) ∈ Set.range S.prodHom :=
  Iff.rfl

/-- `rightPureIdeal` equals `p_B(ker p_A)`. -/
theorem rightPureIdeal_eq_map_ker :
    S.rightPureIdeal = Ideal.map S.projRight.toRingHom (RingHom.ker S.projLeft.toRingHom) := by
  ext b
  rw [mem_rightPureIdeal_iff]
  constructor
  · rintro ⟨t, ht⟩
    have htL : t ∈ RingHom.ker S.projLeft.toRingHom := congrArg Prod.fst ht
    have htR : S.projRight t = b := congrArg Prod.snd ht
    rw [← htR]
    exact Ideal.mem_map_of_mem S.projRight.toRingHom htL
  · intro hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨t, htL, rfl⟩
      have htL' : S.projLeft t = 0 := htL
      refine ⟨t, ?_⟩
      rw [prodHom_apply, htL']
      rfl
    · exact S.rightPureIdeal.zero_mem
    · intro x y _ _ hx hy
      exact S.rightPureIdeal.add_mem hx hy
    · intro c x _ hx
      exact S.rightPureIdeal.smul_mem c hx

/-- Kernel of `T → A → A ⧸ J_A` is `ker p_A ⊔ ker p_B`. -/
protected theorem ker_mk_comp_projLeft :
    RingHom.ker ((Ideal.Quotient.mk S.leftPureIdeal).comp S.projLeft.toRingHom) =
      RingHom.ker S.projLeft.toRingHom ⊔ RingHom.ker S.projRight.toRingHom := by
  ext t
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_leftPureIdeal_iff,
    Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu⟩
    have huL : S.projLeft u = S.projLeft t := congrArg Prod.fst hu
    have huR : u ∈ RingHom.ker S.projRight.toRingHom := congrArg Prod.snd hu
    refine ⟨t - u, ?_, u, huR, sub_add_cancel t u⟩
    change S.projLeft (t - u) = 0
    rw [map_sub, huL, sub_self]
  · rintro ⟨v, hv, u, hu, rfl⟩
    have hv' : S.projLeft v = 0 := hv
    have hu' : S.projRight u = 0 := hu
    refine ⟨u, ?_⟩
    rw [prodHom_apply, hu', map_add]
    change (S.projLeft u, 0) = (S.projLeft v + S.projLeft u, 0)
    rw [hv', zero_add]

/-- Kernel of `T → B → B ⧸ J_B` is `ker p_A ⊔ ker p_B`. -/
protected theorem ker_mk_comp_projRight :
    RingHom.ker ((Ideal.Quotient.mk S.rightPureIdeal).comp S.projRight.toRingHom) =
      RingHom.ker S.projLeft.toRingHom ⊔ RingHom.ker S.projRight.toRingHom := by
  ext t
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_rightPureIdeal_iff,
    Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu⟩
    have huL : u ∈ RingHom.ker S.projLeft.toRingHom := congrArg Prod.fst hu
    have huR : S.projRight u = S.projRight t := congrArg Prod.snd hu
    refine ⟨u, huL, t - u, ?_, add_sub_cancel u t⟩
    change S.projRight (t - u) = 0
    rw [map_sub, huR, sub_self]
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hu' : S.projLeft u = 0 := hu
    have hv' : S.projRight v = 0 := hv
    refine ⟨u, ?_⟩
    rw [prodHom_apply, hu', map_add]
    change (0, S.projRight u) = (0, S.projRight u + S.projRight v)
    rw [hv', add_zero]

/-- **Ribet–Wiles Fiber-Product Congruence Ring Isomorphism**: for any split Hecke pair
`(p_A, p_B) : T ↪ A × B`, the quotients `A ⧸ J_A` and `B ⧸ J_B` are canonically isomorphic via
`p_A(t) mod J_A ↦ p_B(t) mod J_B`. -/
noncomputable def congruenceRingEquiv :
    (A ⧸ S.leftPureIdeal) ≃+* (B ⧸ S.rightPureIdeal) :=
  (RingHom.quotientKerEquivOfSurjective
    (f := (Ideal.Quotient.mk S.leftPureIdeal).comp S.projLeft.toRingHom)
    (Ideal.Quotient.mk_surjective.comp S.surjective_projLeft)).symm.trans
    ((Ideal.quotEquivOfEq (S.ker_mk_comp_projLeft.trans S.ker_mk_comp_projRight.symm)).trans
      (RingHom.quotientKerEquivOfSurjective
        (f := (Ideal.Quotient.mk S.rightPureIdeal).comp S.projRight.toRingHom)
        (Ideal.Quotient.mk_surjective.comp S.surjective_projRight)))

/-- `congruenceRingEquiv` sends the residue class of `p_A(t)` to the residue class of `p_B(t)`. -/
@[simp]
theorem congruenceRingEquiv_mk_projLeft (t : T) :
    S.congruenceRingEquiv (Ideal.Quotient.mk S.leftPureIdeal (S.projLeft t)) =
      Ideal.Quotient.mk S.rightPureIdeal (S.projRight t) := by
  let fL := (Ideal.Quotient.mk S.leftPureIdeal).comp S.projLeft.toRingHom
  have hL : Ideal.Quotient.mk S.leftPureIdeal (S.projLeft t) = fL t := rfl
  unfold congruenceRingEquiv
  rw [hL, RingEquiv.trans_apply, RingEquiv.trans_apply,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- Inverse of `congruenceRingEquiv` sends `p_B(t) mod J_B` back to `p_A(t) mod J_A`. -/
@[simp]
theorem congruenceRingEquiv_symm_mk_projRight (t : T) :
    S.congruenceRingEquiv.symm (Ideal.Quotient.mk S.rightPureIdeal (S.projRight t)) =
      Ideal.Quotient.mk S.leftPureIdeal (S.projLeft t) := by
  apply S.congruenceRingEquiv.injective
  rw [RingEquiv.apply_symm_apply, congruenceRingEquiv_mk_projLeft]

/-- `(p_A, p_B) : T → A × B` is surjective (so `T ≅ A × B` splits) iff `J_A = ⊤`. -/
theorem surjective_prodHom_iff_leftPureIdeal_eq_top :
    Function.Surjective S.prodHom ↔ S.leftPureIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_leftPureIdeal_iff]
  constructor
  · exact fun hsurj ↦ hsurj (1, 0)
  · rintro ⟨e, he⟩ ⟨a, b⟩
    obtain ⟨x, rfl⟩ := S.surjective_projLeft a
    obtain ⟨y, rfl⟩ := S.surjective_projRight b
    have heL : S.projLeft e = 1 := congrArg Prod.fst he
    have heR : S.projRight e = 0 := congrArg Prod.snd he
    refine ⟨e * x + (1 - e) * y, ?_⟩
    rw [prodHom_apply]
    ext
    · simp only [map_add, map_mul, map_sub, map_one, heL, sub_self, zero_mul, one_mul, add_zero]
    · simp only [map_add, map_mul, map_sub, map_one, heR, sub_zero, zero_mul, one_mul, zero_add]

/-- `(p_A, p_B) : T → A × B` is surjective iff `J_B = ⊤`. -/
theorem surjective_prodHom_iff_rightPureIdeal_eq_top :
    Function.Surjective S.prodHom ↔ S.rightPureIdeal = ⊤ := by
  rw [surjective_prodHom_iff_leftPureIdeal_eq_top, ← Ideal.Quotient.subsingleton_iff,
    ← Ideal.Quotient.subsingleton_iff]
  exact S.congruenceRingEquiv.toEquiv.subsingleton_congr

end General

section AugmentedLeft

variable {O T B : Type*} [CommRing O] [CommRing T] [CommRing B] [Algebra O T] [Algebra O B]
variable (S : SplitHeckePair O T O B)

/-- The `O`-algebra augmentation induced by `projLeft : T →ₐ[O] O` of a `SplitHeckePair O T O B`. -/
def toAugmentedAlgebra : AugmentedAlgebra O T :=
  ⟨S.projLeft⟩

/-- Unfolding of `toAugmentedAlgebra`. -/
@[simp]
theorem toAugmentedAlgebra_aug : S.toAugmentedAlgebra.aug = S.projLeft :=
  rfl

/-- Every element of `ker p_B` annihilates `ker p_O` because `ker p_O ⊓ ker p_B = ⊥`. -/
theorem ker_projRight_le_augAnnihilator :
    RingHom.ker S.projRight.toRingHom ≤ S.toAugmentedAlgebra.augAnnihilator := by
  intro t ht
  rw [AugmentedAlgebra.mem_augAnnihilator_iff]
  intro x hx
  have hxL : S.projLeft x = 0 := hx
  have htR : S.projRight t = 0 := ht
  apply S.injective_prod
  change (S.projLeft (t * x), S.projRight (t * x)) = (S.projLeft 0, S.projRight 0)
  rw [map_mul, map_mul, hxL, htR, mul_zero, zero_mul, map_zero, map_zero]

/-- Unconditionally, the pure-left ideal `J_O` is contained in Wiles's $\eta$-ideal. -/
theorem leftPureIdeal_le_etaIdeal :
    S.leftPureIdeal ≤ S.toAugmentedAlgebra.etaIdeal := by
  rw [leftPureIdeal_eq_map_ker]
  exact Ideal.map_mono S.ker_projRight_le_augAnnihilator

/-- Exact criterion: `ker p_B = Ann_T(ker π)` if and only if `J_B` has zero annihilator in `B`. -/
theorem ker_projRight_eq_augAnnihilator_iff :
    RingHom.ker S.projRight.toRingHom = S.toAugmentedAlgebra.augAnnihilator ↔
      (S.rightPureIdeal : Submodule B B).annihilator = ⊥ := by
  constructor
  · intro hker
    rw [eq_bot_iff]
    intro b hb
    obtain ⟨t, rfl⟩ := S.surjective_projRight b
    suffices t ∈ RingHom.ker S.projRight.toRingHom by exact this
    rw [hker, AugmentedAlgebra.mem_augAnnihilator_iff]
    intro x hx
    have hxL : S.projLeft x = 0 := hx
    have hxB : S.projRight x ∈ S.rightPureIdeal := by
      rw [mem_rightPureIdeal_iff]
      exact ⟨x, by rw [prodHom_apply, hxL]⟩
    have hmul : S.projRight t * S.projRight x = 0 := by
      simpa only [smul_eq_mul] using Submodule.mem_annihilator.mp hb _ hxB
    apply S.injective_prod
    change (S.projLeft (t * x), S.projRight (t * x)) = (S.projLeft 0, S.projRight 0)
    rw [map_mul, map_mul, hxL, mul_zero, hmul, map_zero, map_zero]
  · intro hann
    apply le_antisymm S.ker_projRight_le_augAnnihilator
    intro t ht
    suffices S.projRight t ∈ (S.rightPureIdeal : Submodule B B).annihilator by
      rw [hann, Submodule.mem_bot] at this
      exact this
    rw [Submodule.mem_annihilator]
    rintro b ⟨x, hx⟩
    have hxL : x ∈ S.toAugmentedAlgebra.augIdeal := congrArg Prod.fst hx
    have hxR : S.projRight x = b := congrArg Prod.snd hx
    have htx : t * x = 0 := S.toAugmentedAlgebra.mem_augAnnihilator_iff.mp ht x hxL
    rw [smul_eq_mul, ← hxR, ← map_mul, htx, map_zero]

/-- When `Ann_B(J_B) = ⊥`, the fiber-product ideal `J_O` coincides with Wiles's `etaIdeal`. -/
theorem leftPureIdeal_eq_etaIdeal_of_annihilator_eq_bot
    (hAnn : (S.rightPureIdeal : Submodule B B).annihilator = ⊥) :
    S.leftPureIdeal = S.toAugmentedAlgebra.etaIdeal := by
  rw [leftPureIdeal_eq_map_ker, S.ker_projRight_eq_augAnnihilator_iff.mpr hAnn]
  rfl

/-- Canonical isomorphism `O ⧸ η_π ≃+* B ⧸ J_B` between Wiles's congruence quotient and the
complement quotient ring when `Ann_B(J_B) = ⊥`. -/
noncomputable def congruenceQuotientRingEquiv
    (hAnn : (S.rightPureIdeal : Submodule B B).annihilator = ⊥) :
    S.toAugmentedAlgebra.CongruenceQuotient ≃+* (B ⧸ S.rightPureIdeal) :=
  (Ideal.quotEquivOfEq (S.leftPureIdeal_eq_etaIdeal_of_annihilator_eq_bot hAnn).symm).trans
    S.congruenceRingEquiv

/-- When `Ann_B(J_B) = ⊥`, a nontrivial congruence `η_π ≠ ⊤` holds if and only if `T` does not
split as `O × B` along `(π, p_B)`. -/
theorem etaIdeal_ne_top_iff_not_surjective_prodHom
    (hAnn : (S.rightPureIdeal : Submodule B B).annihilator = ⊥) :
    S.toAugmentedAlgebra.etaIdeal ≠ ⊤ ↔ ¬ Function.Surjective S.prodHom := by
  rw [surjective_prodHom_iff_leftPureIdeal_eq_top,
    S.leftPureIdeal_eq_etaIdeal_of_annihilator_eq_bot hAnn]

end AugmentedLeft

end SplitHeckePair

/-! ### 3. Symmetric Gorenstein Algebras and Wiles's Principal $\eta$-Ideal Theorem -/

/-- A finite free commutative `O`-algebra `T` equipped with a perfect `T`-associative `O`-bilinear
pairing `⟨·, ·⟩ : T →ₗ[O] T →ₗ[O] O` (`⟨t * x, y⟩ = ⟨x, t * y⟩`), realizing the `T`-linear
self-duality `T ≃ₗ[T] Hom_O(T, O)` of a finite flat symmetric Gorenstein `O`-algebra
(Wiles 1995, Appendix, and Diamond–Im 1995, §11). -/
structure SymmetricGorensteinAlgebra (O T : Type*) [CommRing O] [CommRing T] [Algebra O T] where
  /-- `T` is finitely generated as an `O`-module. -/
  finite : Module.Finite O T
  /-- `T` is free as an `O`-module. -/
  free : Module.Free O T
  /-- The `O`-bilinear trace/duality pairing `⟨·, ·⟩ : T →ₗ[O] T →ₗ[O] O`. -/
  pairing : T →ₗ[O] T →ₗ[O] O
  /-- `T`-associativity (Frobenius property): `⟨t * x, y⟩ = ⟨x, t * y⟩`. -/
  pairing_mul_left : ∀ t x y : T, pairing (t * x) y = pairing x (t * y)
  /-- Perfectness: `x ↦ ⟨x, ·⟩` is an `O`-linear bijection `T → Module.Dual O T`. -/
  bijective_pairing : Function.Bijective pairing

namespace SymmetricGorensteinAlgebra

variable {O T : Type*} [CommRing O] [CommRing T] [Algebra O T]
variable (G : SymmetricGorensteinAlgebra O T)

/-- Every `T`-associative pairing on a commutative unital algebra `T` is symmetric. -/
theorem pairing_symm (x y : T) : G.pairing x y = G.pairing y x := by
  calc
    G.pairing x y = G.pairing (x * 1) y := by rw [mul_one]
    _ = G.pairing 1 (x * y) := G.pairing_mul_left x 1 y
    _ = G.pairing 1 (y * x) := by rw [mul_comm]
    _ = G.pairing (y * 1) x := (G.pairing_mul_left y 1 x).symm
    _ = G.pairing y x := by rw [mul_one]

/-- `T`-associativity in the second argument: `⟨x * t, y⟩ = ⟨x, t * y⟩`. -/
theorem pairing_mul_right (x t y : T) : G.pairing (x * t) y = G.pairing x (t * y) := by
  rw [mul_comm x t]
  exact G.pairing_mul_left t x y

/-- The `O`-linear self-duality isomorphism `T ≃ₗ[O] Module.Dual O T` induced by `G.pairing`. -/
noncomputable def dualLinearEquiv : T ≃ₗ[O] Module.Dual O T :=
  LinearEquiv.ofBijective G.pairing G.bijective_pairing

/-- Evaluation of `dualLinearEquiv` coincides with `G.pairing`. -/
@[simp]
theorem dualLinearEquiv_apply (x y : T) : G.dualLinearEquiv x y = G.pairing x y :=
  rfl

/-- Multiplicity-one generation of `Module.Dual O T` over `T`: the functional `⟨1, ·⟩` generates
`Hom_O(T, O)` as a cyclic `T`-module. -/
theorem exists_cyclic_dual_generator (G : SymmetricGorensteinAlgebra O T) :
    ∃ φ : Module.Dual O T, ∀ ψ : Module.Dual O T, ∃ t : T, ∀ x : T, ψ x = φ (t * x) := by
  refine ⟨G.pairing 1, fun ψ ↦ ?_⟩
  obtain ⟨t, ht⟩ := G.bijective_pairing.surjective ψ
  refine ⟨t, fun x ↦ ?_⟩
  rw [← ht, ← G.pairing_mul_left t 1 x, mul_one]

/-- The unique dual element `t_π ∈ T` representing an augmentation `π` via `⟨t_π, x⟩ = π x`. -/
noncomputable def dualGen (A : AugmentedAlgebra O T) : T :=
  G.dualLinearEquiv.symm A.aug.toLinearMap

/-- Defining pairing property of `dualGen`: `⟨t_π, x⟩ = π x` for all `x : T`. -/
@[simp]
theorem pairing_dualGen (A : AugmentedAlgebra O T) (x : T) :
    G.pairing (G.dualGen A) x = A.aug x := by
  change G.dualLinearEquiv (G.dualLinearEquiv.symm A.aug.toLinearMap) x = A.aug x
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Uniqueness characterization of `dualGen`. -/
theorem eq_dualGen_iff (A : AugmentedAlgebra O T) (t : T) :
    t = G.dualGen A ↔ ∀ x : T, G.pairing t x = A.aug x := by
  constructor
  · rintro rfl x
    exact G.pairing_dualGen A x
  · intro ht
    apply G.bijective_pairing.injective
    ext x
    rw [ht x, G.pairing_dualGen A x]

/-- The dual generator `t_π` lies in the augmentation annihilator `Ann_T(ker π)`. -/
theorem dualGen_mem_augAnnihilator (A : AugmentedAlgebra O T) :
    G.dualGen A ∈ A.augAnnihilator := by
  rw [AugmentedAlgebra.mem_augAnnihilator_iff]
  intro x hx
  have hx0 : A.aug x = 0 := hx
  apply G.bijective_pairing.injective
  ext y
  rw [map_zero, LinearMap.zero_apply, mul_comm, G.pairing_mul_left, G.pairing_dualGen,
    map_mul, hx0, zero_mul]

/-- Every `z ∈ Ann_T(ker π)` equals `⟨z, 1⟩ • t_π`. -/
theorem eq_pairing_one_smul_dualGen_of_mem_augAnnihilator (A : AugmentedAlgebra O T)
    {z : T} (hz : z ∈ A.augAnnihilator) :
    z = G.pairing z 1 • G.dualGen A := by
  apply G.bijective_pairing.injective
  ext x
  have hzx : z * x = A.aug x • z :=
    (A.mem_augAnnihilator_iff_forall_mul_eq z).mp hz x
  calc
    G.pairing z x = G.pairing (z * 1) x := by rw [mul_one]
    _ = G.pairing 1 (z * x) := G.pairing_mul_left z 1 x
    _ = G.pairing 1 (A.aug x • z) := by rw [hzx]
    _ = A.aug x * G.pairing 1 z := by rw [map_smul, smul_eq_mul]
    _ = G.pairing z 1 * G.pairing (G.dualGen A) x := by
      rw [G.pairing_symm 1 z, G.pairing_dualGen, mul_comm]
    _ = G.pairing (G.pairing z 1 • G.dualGen A) x := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- **Rank-1 Freeness of `Ann_T(ker π)`**: for any symmetric Gorenstein `O`-algebra `T` and
augmentation `π`, `r ↦ r • t_π` is an `O`-linear isomorphism `O ≃ₗ[O] Ann_T(ker π)` with
explicit inverse `z ↦ ⟨z, 1⟩`. -/
noncomputable def augAnnihilatorEquiv (A : AugmentedAlgebra O T) :
    O ≃ₗ[O] A.augAnnihilator.restrictScalars O where
  toFun r :=
    ⟨r • G.dualGen A,
      (A.augAnnihilator.restrictScalars O).smul_mem r (G.dualGen_mem_augAnnihilator A)⟩
  map_add' r₁ r₂ := Subtype.ext (add_smul r₁ r₂ (G.dualGen A))
  map_smul' c r := Subtype.ext (mul_smul c r (G.dualGen A))
  invFun z := G.pairing z.1 1
  left_inv r := by
    dsimp only
    rw [map_smul, LinearMap.smul_apply, G.pairing_dualGen, map_one, smul_eq_mul, mul_one]
  right_inv z :=
    Subtype.ext (G.eq_pairing_one_smul_dualGen_of_mem_augAnnihilator A z.2).symm

/-- `augAnnihilatorEquiv` maps `1 : O` to `dualGen`. -/
@[simp]
theorem augAnnihilatorEquiv_one_coe (A : AugmentedAlgebra O T) :
    ((G.augAnnihilatorEquiv A 1 : A.augAnnihilator.restrictScalars O) : T) = G.dualGen A :=
  one_smul O (G.dualGen A)

/-- Explicit rank-`1` `O`-basis of `Ann_T(ker π)` indexed by `Unit`. -/
noncomputable def augAnnihilatorBasis (A : AugmentedAlgebra O T) :
    Module.Basis Unit O (A.augAnnihilator.restrictScalars O) :=
  (Module.Basis.singleton Unit O).map (G.augAnnihilatorEquiv A)

/-- In a symmetric Gorenstein `O`-algebra, `Ann_T(ker π)` is the principal ideal `(t_π)`. -/
theorem augAnnihilator_eq_span_dualGen (A : AugmentedAlgebra O T) :
    A.augAnnihilator = Ideal.span {G.dualGen A} := by
  apply le_antisymm
  · intro z hz
    rw [Ideal.mem_span_singleton]
    refine ⟨algebraMap O T (G.pairing z 1), ?_⟩
    rw [mul_comm, ← Algebra.smul_def]
    exact G.eq_pairing_one_smul_dualGen_of_mem_augAnnihilator A hz
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact G.dualGen_mem_augAnnihilator A

/-- **Wiles's Principal $\eta$-Ideal Theorem** (Wiles 1995, Appendix): in a finite free symmetric
Gorenstein `O`-algebra `T` with augmentation `π : T →ₐ[O] O`, Wiles's congruence ideal
`η_π = π(Ann_T(ker π))` is principal, generated by `π(t_π)`. -/
theorem gorenstein_dual_generator_eta (A : AugmentedAlgebra O T) :
    A.etaIdeal = Ideal.span {A.aug (G.dualGen A)} := by
  unfold AugmentedAlgebra.etaIdeal
  rw [G.augAnnihilator_eq_span_dualGen A, Ideal.map_span, Set.image_singleton]
  rfl

end SymmetricGorensteinAlgebra

/-! ### 4. Concrete Classical Witnesses: Split Products and Rank-`2` Congruence Fiber Rings -/

section SplitWitness

/-- Split augmented `O`-algebra `O × O` with first-coordinate augmentation `(a, b) ↦ a`. -/
def splitAugmentedAlgebra (O : Type*) [CommRing O] : AugmentedAlgebra O (O × O) :=
  ⟨AlgHom.fst O O O⟩

/-- Evaluation of `splitAugmentedAlgebra`. -/
@[simp]
theorem splitAugmentedAlgebra_aug {O : Type*} [CommRing O] (p : O × O) :
    (splitAugmentedAlgebra O).aug p = p.1 :=
  rfl

/-- Split Hecke pair `(fst, snd) : A × B → A × B`. -/
def splitProdHeckePair (O A B : Type*) [CommRing O] [CommRing A] [CommRing B]
    [Algebra O A] [Algebra O B] : SplitHeckePair O (A × B) A B where
  projLeft := AlgHom.fst O A B
  projRight := AlgHom.snd O A B
  surjective_projLeft a := ⟨(a, 0), rfl⟩
  surjective_projRight b := ⟨(0, b), rfl⟩
  injective_prod _ _ h := h

/-- Coordinate-trace symmetric Gorenstein `O`-algebra structure on `O × O` with
`⟨(a₁, b₁), (a₂, b₂)⟩ = a₁ * a₂ + b₁ * b₂`. -/
noncomputable def splitGorensteinAlgebra (O : Type*) [CommRing O] :
    SymmetricGorensteinAlgebra O (O × O) where
  finite := Module.Finite.of_basis (Module.Basis.finTwoProd O)
  free := Module.Free.of_basis (Module.Basis.finTwoProd O)
  pairing := LinearMap.mk₂ O (fun x y : O × O ↦ x.1 * y.1 + x.2 * y.2)
    (fun x₁ x₂ y ↦ by
      dsimp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun x y₁ y₂ ↦ by
      dsimp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
  pairing_mul_left t x y := by
    change (t.1 * x.1) * y.1 + (t.2 * x.2) * y.2 = x.1 * (t.1 * y.1) + x.2 * (t.2 * y.2)
    ring
  bijective_pairing := by
    constructor
    · intro x y hxy
      have h1 : x.1 * 1 + x.2 * 0 = y.1 * 1 + y.2 * 0 := LinearMap.congr_fun hxy (1, 0)
      have h2 : x.1 * 0 + x.2 * 1 = y.1 * 0 + y.2 * 1 := LinearMap.congr_fun hxy (0, 1)
      ext
      · linear_combination h1
      · linear_combination h2
    · intro φ
      refine ⟨(φ (1, 0), φ (0, 1)), ?_⟩
      apply LinearMap.ext
      rintro ⟨a, b⟩
      have hab : (a, b) = a • ((1 : O), (0 : O)) + b • ((0 : O), (1 : O)) := by
        ext
        · simp
        · simp
      conv_rhs => rw [hab, map_add, map_smul, map_smul]
      change φ (1, 0) * a + φ (0, 1) * b = a * φ (1, 0) + b * φ (0, 1)
      ring

/-- On the split algebra `O × O`, Wiles's `etaIdeal` equals `⊤` (no congruence). -/
@[simp]
theorem etaIdeal_splitAugmentedAlgebra (O : Type*) [CommRing O] :
    (splitAugmentedAlgebra O).etaIdeal = ⊤ := by
  rw [AugmentedAlgebra.etaIdeal_eq_top_iff]
  refine ⟨(1, 0), ?_, rfl⟩
  rw [AugmentedAlgebra.mem_augAnnihilator_iff]
  rintro ⟨a, b⟩ hab
  have ha : a = 0 := hab
  rw [ha]
  ext
  · simp
  · simp

/-- On the split algebra `O × O`, the congruence quotient vanishes (`Subsingleton`). -/
theorem subsingleton_congruenceQuotient_split (O : Type*) [CommRing O] :
    Subsingleton (splitAugmentedAlgebra O).CongruenceQuotient :=
  (splitAugmentedAlgebra O).subsingleton_congruenceQuotient_iff.mpr
    (etaIdeal_splitAugmentedAlgebra O)

end SplitWitness

section CongruenceFiberWitness

/-- The rank-`2` congruence fiber-product `O`-subalgebra
`T_r = {(a, b) ∈ O × O | r ∣ a - b}` modeling a minimal `2`-component Hecke algebra with congruence
modulus `r` (Wiles 1995, Appendix). -/
def congruenceSubalgebra (O : Type*) [CommRing O] (r : O) : Subalgebra O (O × O) where
  carrier := {x : O × O | r ∣ x.1 - x.2}
  mul_mem' := by
    intro x y hx hy
    change r ∣ x.1 * y.1 - x.2 * y.2
    have hsplit : x.1 * y.1 - x.2 * y.2 = (x.1 - x.2) * y.1 + x.2 * (y.1 - y.2) := by
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left hx y.1) (dvd_mul_of_dvd_right hy x.2)
  one_mem' := by
    change r ∣ 1 - 1
    rw [sub_self]
    exact dvd_zero r
  add_mem' := by
    intro x y hx hy
    change r ∣ (x.1 + y.1) - (x.2 + y.2)
    have hsplit : (x.1 + y.1) - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) := by
      abel
    rw [hsplit]
    exact dvd_add hx hy
  zero_mem' := by
    change r ∣ 0 - 0
    rw [sub_self]
    exact dvd_zero r
  algebraMap_mem' c := by
    change r ∣ c - c
    rw [sub_self]
    exact dvd_zero r

/-- Membership in `congruenceSubalgebra O r`. -/
@[simp]
theorem mem_congruenceSubalgebra_iff {O : Type*} [CommRing O] {r : O} (x : O × O) :
    x ∈ congruenceSubalgebra O r ↔ r ∣ x.1 - x.2 :=
  Iff.rfl

/-- Augmented `O`-algebra structure on `congruenceSubalgebra O r` via `(a, b) ↦ a`. -/
def congruenceAugmentedAlgebra (O : Type*) [CommRing O] (r : O) :
    AugmentedAlgebra O (congruenceSubalgebra O r) :=
  ⟨(AlgHom.fst O O O).comp (congruenceSubalgebra O r).val⟩

/-- Evaluation of `congruenceAugmentedAlgebra`. -/
@[simp]
theorem congruenceAugmentedAlgebra_aug {O : Type*} [CommRing O] {r : O}
    (x : congruenceSubalgebra O r) :
    (congruenceAugmentedAlgebra O r).aug x = x.1.1 :=
  rfl

/-- Split Hecke pair `(fst, snd) : T_r ↪ O × O` on `congruenceSubalgebra O r`. -/
def congruenceHeckePair (O : Type*) [CommRing O] (r : O) :
    SplitHeckePair O (congruenceSubalgebra O r) O O where
  projLeft := (AlgHom.fst O O O).comp (congruenceSubalgebra O r).val
  projRight := (AlgHom.snd O O O).comp (congruenceSubalgebra O r).val
  surjective_projLeft a := ⟨⟨(a, a), by simp⟩, rfl⟩
  surjective_projRight b := ⟨⟨(b, b), by simp⟩, rfl⟩
  injective_prod _ _ h := Subtype.ext h

/-- Left projection of `congruenceHeckePair` is the first coordinate. -/
@[simp]
theorem congruenceHeckePair_projLeft {O : Type*} [CommRing O] {r : O}
    (x : congruenceSubalgebra O r) :
    (congruenceHeckePair O r).projLeft x = x.1.1 :=
  rfl

/-- Right projection of `congruenceHeckePair` is the second coordinate. -/
@[simp]
theorem congruenceHeckePair_projRight {O : Type*} [CommRing O] {r : O}
    (x : congruenceSubalgebra O r) :
    (congruenceHeckePair O r).projRight x = x.1.2 :=
  rfl

/-- `toAugmentedAlgebra` of `congruenceHeckePair` equals `congruenceAugmentedAlgebra`. -/
@[simp]
theorem congruenceHeckePair_toAugmentedAlgebra (O : Type*) [CommRing O] (r : O) :
    (congruenceHeckePair O r).toAugmentedAlgebra = congruenceAugmentedAlgebra O r :=
  rfl

/-- Over an integral domain `O` with `r ≠ 0`, `rightPureIdeal` of `congruenceHeckePair O r` has
trivial annihilator. -/
theorem annihilator_rightPureIdeal_congruenceHeckePair (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    ((congruenceHeckePair O r).rightPureIdeal : Submodule O O).annihilator = ⊥ := by
  rw [eq_bot_iff]
  intro b hb
  have hr_mem : r ∈ (congruenceHeckePair O r).rightPureIdeal :=
    ⟨⟨(0, r), ⟨-1, by ring⟩⟩, rfl⟩
  have hmul : b * r = 0 := by
    simpa only [smul_eq_mul] using Submodule.mem_annihilator.mp hb r hr_mem
  exact (mul_eq_zero.mp hmul).resolve_right hr

/-- Explicit `O`-linear equivalence `O × O ≃ₗ[O] congruenceSubalgebra O r` sending
`(b, u) ↦ (b + r * u, b)` over an integral domain `O` with `r ≠ 0`. -/
noncomputable def congruenceLinearEquiv (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    (O × O) ≃ₗ[O] congruenceSubalgebra O r :=
  LinearEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨(p.1 + r * p.2, p.1), ⟨p.2, by ring⟩⟩
       map_add' := fun p q ↦ by
         refine Subtype.ext (Prod.ext ?_ rfl)
         dsimp only [Prod.fst_add, Prod.snd_add, Subalgebra.coe_add]
         ring
       map_smul' := fun c p ↦ by
         refine Subtype.ext (Prod.ext ?_ rfl)
         dsimp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
         ring } : (O × O) →ₗ[O] congruenceSubalgebra O r)
    ⟨fun p q hpq ↦ by
      have h1 : p.1 + r * p.2 = q.1 + r * q.2 :=
        congrArg (fun z : congruenceSubalgebra O r ↦ z.1.1) hpq
      have h2 : p.1 = q.1 :=
        congrArg (fun z : congruenceSubalgebra O r ↦ z.1.2) hpq
      refine Prod.ext h2 (mul_left_cancel₀ hr ?_)
      linear_combination h1 - h2,
    fun x ↦ by
      obtain ⟨u, hu⟩ := x.2
      refine ⟨(x.1.2, u), Subtype.ext (Prod.ext ?_ rfl)⟩
      change x.1.2 + r * u = x.1.1
      linear_combination -hu⟩

/-- Underlying pair of `congruenceLinearEquiv O hr p` is `(p.1 + r * p.2, p.1)`. -/
@[simp]
theorem congruenceLinearEquiv_apply_coe {O : Type*} [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) (p : O × O) :
    ((congruenceLinearEquiv O hr p : congruenceSubalgebra O r) : O × O) = (p.1 + r * p.2, p.1) :=
  rfl

/-- Explicit rank-`2` `O`-basis `(1, 1)` and `(r, 0)` of `congruenceSubalgebra O r`. -/
noncomputable def congruenceBasis (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    Module.Basis (Fin 2) O (congruenceSubalgebra O r) :=
  (Module.Basis.finTwoProd O).map (congruenceLinearEquiv O hr)

/-- Linearized difference coordinate `(a - b) / r` on `congruenceSubalgebra O r`. -/
noncomputable def congruenceDiffLin {O : Type*} [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    congruenceSubalgebra O r →ₗ[O] O :=
  (LinearMap.snd O O O).comp (congruenceLinearEquiv O hr).symm.toLinearMap

private lemma mul_congruenceDiffLin {O : Type*} [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) (x : congruenceSubalgebra O r) :
    r * congruenceDiffLin hr x = x.1.1 - x.1.2 := by
  let p := (congruenceLinearEquiv O hr).symm x
  have hp : congruenceLinearEquiv O hr p = x := LinearEquiv.apply_symm_apply _ x
  have hp1 : p.1 + r * p.2 = x.1.1 :=
    congrArg (fun z : congruenceSubalgebra O r ↦ z.1.1) hp
  have hp2 : p.1 = x.1.2 :=
    congrArg (fun z : congruenceSubalgebra O r ↦ z.1.2) hp
  change r * p.2 = x.1.1 - x.1.2
  linear_combination hp1 - hp2

private lemma mul_congruencePairing_formula {O : Type*} [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) (x y : congruenceSubalgebra O r) :
    r * (x.1.2 * congruenceDiffLin hr y + congruenceDiffLin hr x * y.1.2 +
        r * congruenceDiffLin hr x * congruenceDiffLin hr y) =
      x.1.1 * y.1.1 - x.1.2 * y.1.2 := by
  have hx : x.1.1 = x.1.2 + r * congruenceDiffLin hr x := by
    linear_combination -(mul_congruenceDiffLin hr x)
  have hy : y.1.1 = y.1.2 + r * congruenceDiffLin hr y := by
    linear_combination -(mul_congruenceDiffLin hr y)
  rw [hx, hy]
  ring

/-- **Unimodular Gorenstein Structure on `T_r`**: over an integral domain `O` with `r ≠ 0`,
`congruenceSubalgebra O r` is a finite free symmetric Gorenstein `O`-algebra under the divided
difference trace pairing `⟨(a₁, b₁), (a₂, b₂)⟩ = (a₁ a₂ - b₁ b₂) / r`. -/
noncomputable def congruenceGorensteinAlgebra (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    SymmetricGorensteinAlgebra O (congruenceSubalgebra O r) where
  finite := Module.Finite.of_basis (congruenceBasis O hr)
  free := Module.Free.of_basis (congruenceBasis O hr)
  pairing := LinearMap.mk₂ O
    (fun x y : congruenceSubalgebra O r ↦
      x.1.2 * congruenceDiffLin hr y + congruenceDiffLin hr x * y.1.2 +
        r * congruenceDiffLin hr x * congruenceDiffLin hr y)
    (fun x₁ x₂ y ↦ by
      rw [map_add]
      change (x₁.1.2 + x₂.1.2) * congruenceDiffLin hr y +
          (congruenceDiffLin hr x₁ + congruenceDiffLin hr x₂) * y.1.2 +
          r * (congruenceDiffLin hr x₁ + congruenceDiffLin hr x₂) * congruenceDiffLin hr y = _
      ring)
    (fun c x y ↦ by
      rw [map_smul, smul_eq_mul]
      change (c * x.1.2) * congruenceDiffLin hr y +
          (c * congruenceDiffLin hr x) * y.1.2 +
          r * (c * congruenceDiffLin hr x) * congruenceDiffLin hr y = _
      ring)
    (fun x y₁ y₂ ↦ by
      rw [map_add]
      change x.1.2 * (congruenceDiffLin hr y₁ + congruenceDiffLin hr y₂) +
          congruenceDiffLin hr x * (y₁.1.2 + y₂.1.2) +
          r * congruenceDiffLin hr x * (congruenceDiffLin hr y₁ + congruenceDiffLin hr y₂) = _
      ring)
    (fun c x y ↦ by
      rw [map_smul, smul_eq_mul]
      change x.1.2 * (c * congruenceDiffLin hr y) +
          congruenceDiffLin hr x * (c * y.1.2) +
          r * congruenceDiffLin hr x * (c * congruenceDiffLin hr y) = _
      ring)
  pairing_mul_left t x y := by
    apply mul_left_cancel₀ hr
    dsimp only [LinearMap.mk₂_apply]
    rw [mul_congruencePairing_formula hr (t * x) y, mul_congruencePairing_formula hr x (t * y)]
    change (t.1.1 * x.1.1) * y.1.1 - (t.1.2 * x.1.2) * y.1.2 =
      x.1.1 * (t.1.1 * y.1.1) - x.1.2 * (t.1.2 * y.1.2)
    ring
  bijective_pairing := by
    let e := congruenceLinearEquiv O hr
    have he10 : congruenceDiffLin hr (e (1, 0)) = 0 := by
      change ((e.symm (e (1, 0))).2 : O) = 0
      rw [LinearEquiv.symm_apply_apply]
    have he01 : congruenceDiffLin hr (e (0, 1)) = 1 := by
      change ((e.symm (e (0, 1))).2 : O) = 1
      rw [LinearEquiv.symm_apply_apply]
    have he10_snd : ((e (1, 0) : congruenceSubalgebra O r) : O × O).2 = 1 := by
      rw [congruenceLinearEquiv_apply_coe]
    have he01_snd : ((e (0, 1) : congruenceSubalgebra O r) : O × O).2 = 0 := by
      rw [congruenceLinearEquiv_apply_coe]
    constructor
    · intro x₁ x₂ h12
      have hA := LinearMap.congr_fun h12 (e (1, 0))
      have hB := LinearMap.congr_fun h12 (e (0, 1))
      dsimp only [LinearMap.mk₂_apply] at hA hB
      rw [he10, he10_snd] at hA
      rw [he01, he01_snd] at hB
      have hu : congruenceDiffLin hr x₁ = congruenceDiffLin hr x₂ := by
        linear_combination hA
      have hb : x₁.1.2 = x₂.1.2 := by
        linear_combination hB - r * hu
      have hx₁ := mul_congruenceDiffLin hr x₁
      have hx₂ := mul_congruenceDiffLin hr x₂
      refine Subtype.ext (Prod.ext ?_ hb)
      linear_combination -hx₁ + hx₂ + hb + r * hu
    · intro φ
      let c := φ (e (1, 0))
      let d := φ (e (0, 1))
      refine ⟨e (d - r * c, c), ?_⟩
      have hx_snd : ((e (d - r * c, c) : congruenceSubalgebra O r) : O × O).2 = d - r * c := by
        rw [congruenceLinearEquiv_apply_coe]
      have hx_diff : congruenceDiffLin hr (e (d - r * c, c)) = c := by
        change ((e.symm (e (d - r * c, c))).2 : O) = c
        rw [LinearEquiv.symm_apply_apply]
      apply LinearMap.ext
      intro y
      have hy_decomp : y = y.1.2 • e (1, 0) + congruenceDiffLin hr y • e (0, 1) := by
        have hy_diff := mul_congruenceDiffLin hr y
        have he10_coe : ((e (1, 0) : congruenceSubalgebra O r) : O × O) = (1 + r * 0, 1) :=
          congruenceLinearEquiv_apply_coe hr (1, 0)
        have he01_coe : ((e (0, 1) : congruenceSubalgebra O r) : O × O) = (0 + r * 1, 0) :=
          congruenceLinearEquiv_apply_coe hr (0, 1)
        apply Subtype.ext
        change (y : O × O) =
          y.1.2 • ((e (1, 0) : congruenceSubalgebra O r) : O × O) +
            congruenceDiffLin hr y • ((e (0, 1) : congruenceSubalgebra O r) : O × O)
        rw [he10_coe, he01_coe]
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          linear_combination -hy_diff
        · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          ring
      conv_rhs => rw [hy_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [LinearMap.mk₂_apply]
      rw [hx_snd, hx_diff]
      change (d - r * c) * congruenceDiffLin hr y + c * y.1.2 + r * c * congruenceDiffLin hr y =
        y.1.2 * c + congruenceDiffLin hr y * d
      ring

/-- Defining identity `r * ⟨x, y⟩ = x.1 * y.1 - x.2 * y.2` on `congruenceGorensteinAlgebra`. -/
theorem mul_pairing_congruenceGorensteinAlgebra {O : Type*} [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) (x y : congruenceSubalgebra O r) :
    r * (congruenceGorensteinAlgebra O hr).pairing x y = x.1.1 * y.1.1 - x.1.2 * y.1.2 :=
  mul_congruencePairing_formula hr x y

/-- In `congruenceSubalgebra O r`, the Gorenstein dual generator of `π(a, b) = a` is `(r, 0)`. -/
theorem dualGen_congruenceGorensteinAlgebra (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    (congruenceGorensteinAlgebra O hr).dualGen (congruenceAugmentedAlgebra O r) =
      ⟨(r, 0), ⟨1, by ring⟩⟩ := by
  symm
  rw [SymmetricGorensteinAlgebra.eq_dualGen_iff]
  intro y
  apply mul_left_cancel₀ hr
  rw [mul_pairing_congruenceGorensteinAlgebra hr, congruenceAugmentedAlgebra_aug]
  change r * y.1.1 - 0 * y.1.2 = r * y.1.1
  ring

/-- On `congruenceSubalgebra O r`, Wiles's `etaIdeal` equals the principal ideal `(r)`. -/
@[simp]
theorem etaIdeal_congruenceAugmentedAlgebra (O : Type*) [CommRing O] [IsDomain O]
    {r : O} (hr : r ≠ 0) :
    (congruenceAugmentedAlgebra O r).etaIdeal = Ideal.span {r} := by
  rw [(congruenceGorensteinAlgebra O hr).gorenstein_dual_generator_eta,
    dualGen_congruenceGorensteinAlgebra O hr]
  rfl

/-- Over `ℤ`, the congruence quotient of `T_p = {(a, b) ∈ ℤ × ℤ | p ∣ a - b}` for any `p ≠ 0` is
canonically isomorphic to `ZMod p`. -/
noncomputable def congruenceQuotientIntEquivZMod (p : ℕ) [NeZero p] :
    (congruenceAugmentedAlgebra ℤ (p : ℤ)).CongruenceQuotient ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (etaIdeal_congruenceAugmentedAlgebra ℤ
      (Nat.cast_ne_zero.mpr (NeZero.ne p)))).trans
    (Int.quotientSpanEquivZMod (p : ℤ))

/-- Over `ℤ_[p]`, the congruence quotient of `T_p = {(a, b) ∈ ℤ_[p] × ℤ_[p] | p ∣ a - b}` is
canonically isomorphic to `ZMod p`. -/
noncomputable def congruenceQuotientPadicEquivZMod (p : ℕ) [Fact (Nat.Prime p)] :
    (congruenceAugmentedAlgebra ℤ_[p] (p : ℤ_[p])).CongruenceQuotient ≃+* ZMod p :=
  (Ideal.quotEquivOfEq
      ((etaIdeal_congruenceAugmentedAlgebra ℤ_[p] (PadicInt.irreducible_p (p := p)).ne_zero).trans
        (PadicInt.maximalIdeal_eq_span_p (p := p)).symm)).trans
    PadicInt.residueField

end CongruenceFiberWitness

end ModularityLifting.IharaCongruence.GorensteinAlgebra
