module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.CircularUnitDistribution
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.SouleNormClasses
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1

/-!
# Soulé's K-Theory Lifting and Étale Chern Characters

This module formalizes Soulé's étale Chern character lifting from algebraic $K$-theory to
Tate-twisted continuous Galois cohomology:

* **$K_1$-torsion and mod-$m$ universal-coefficient $K_2$ group**:
  `k1Torsion`, `k1TorsionOfRootOfUnity`, `K2Mod`, `K2Mod.ofMilnorK2`, `K2Mod.bockstein`,
  `K2Mod.map`, `bottElement`, and the exactness theorems
  `K2Mod.range_ofMilnorK2_eq_ker_bockstein`, `K2Mod.bockstein_surjective`, and
  `K2Mod.ker_ofMilnorK2_eq_nsmul_range`.
* **Étale Chern characters $c_{1,1}$ on $K_1$ and $c_{1,0}$ on $K_2(-; \mathbb{Z}/p^n)$**:
  `k1EtaleChern11`, `k1EtaleChern11_ofUnits`, `k2ModEtaleChern10`, and the Bott-Chern identity
  `k2ModEtaleChern10_bottElement` showing $c_{1,0}(\beta_n) = \zeta_{p^n}$.
* **Iterated cup powers and Soulé's transfer-Chern lifting theorem**:
  `tateTwistH0Pow`, `tateTwistH0Pow_tateTwistGen`, `souleChernProduct`, `souleChernTransfer`,
  `souleChernTransfer_ofUnits_bottElement`, the $S_p$-unit range theorem
  `souleClassLevel_mem_range_souleChernTransfer`, and the concrete witness
  `witness_souleChernLifting_rat_p5_i3` over $\mathbb{Q}$ at $p = 5$, $i = 3$, $n = 1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open TauCeti TauCeti.ContCohomology NumberField

namespace NumberField.CyclotomicSoule

/-! ## Section 1: $K_1$-Torsion and Mod-$m$ Universal-Coefficient $K_2$ Group -/

section KTheoryMod

/-- The `m`-torsion subgroup `K₁(R)[m]` of `TauCeti.AlgebraicK1 R`. -/
noncomputable def k1Torsion (R : Type*) [CommRing R] (m : ℕ) : Subgroup (TauCeti.AlgebraicK1 R) :=
  (powMonoidHom m : TauCeti.AlgebraicK1 R →* TauCeti.AlgebraicK1 R).ker

/-- Characterization of membership in `k1Torsion R m`. -/
@[simp] theorem mem_k1Torsion_iff {R : Type*} [CommRing R] {m : ℕ}
    {x : TauCeti.AlgebraicK1 R} : x ∈ k1Torsion R m ↔ x ^ m = 1 :=
  Iff.rfl

/-- Functoriality of `k1Torsion` along ring homomorphisms. -/
noncomputable def k1Torsion.map {R S : Type*} [CommRing R] [CommRing S] (m : ℕ) (f : R →+* S) :
    k1Torsion R m →* k1Torsion S m where
  toFun x := ⟨TauCeti.AlgebraicK1.map f x.1, by
    rw [mem_k1Torsion_iff, ← map_pow, mem_k1Torsion_iff.mp x.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

/-- Evaluation of `k1Torsion.map` on underlying elements of `AlgebraicK1`. -/
@[simp] theorem k1Torsion.val_map {R S : Type*} [CommRing R] [CommRing S] (m : ℕ)
    (f : R →+* S) (x : k1Torsion R m) :
    ((k1Torsion.map m f x : k1Torsion S m) : TauCeti.AlgebraicK1 S) =
      TauCeti.AlgebraicK1.map f x.1 := by
  rfl

/-- Functoriality of `k1Torsion.map` on the identity ring homomorphism. -/
@[simp] theorem k1Torsion.map_id (R : Type*) [CommRing R] (m : ℕ) :
    k1Torsion.map m (RingHom.id R) = MonoidHom.id (k1Torsion R m) := by
  apply MonoidHom.ext; intro x; apply Subtype.ext
  change TauCeti.AlgebraicK1.map (RingHom.id R) x.1 = x.1
  rw [TauCeti.AlgebraicK1.map_id]; rfl

/-- Functoriality of `k1Torsion.map` under composition of ring homomorphisms. -/
theorem k1Torsion.map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (m : ℕ) (g : S →+* T) (f : R →+* S) :
    k1Torsion.map m (g.comp f) = (k1Torsion.map m g).comp (k1Torsion.map m f) := by
  apply MonoidHom.ext; intro x; apply Subtype.ext
  change TauCeti.AlgebraicK1.map (g.comp f) x.1 =
    TauCeti.AlgebraicK1.map g (TauCeti.AlgebraicK1.map f x.1)
  rw [TauCeti.AlgebraicK1.map_comp]; rfl

/-- The `m`-torsion class in `K₁(R)[m]` attached to an `m`-th root of unity `ζ ∈ Rˣ`. -/
noncomputable def k1TorsionOfRootOfUnity (R : Type*) [CommRing R] (m : ℕ) (ζ : Rˣ)
    (hζ : ζ ^ m = 1) : k1Torsion R m :=
  ⟨TauCeti.AlgebraicK1.ofUnits R ζ, by
    rw [mem_k1Torsion_iff, ← map_pow, hζ, map_one]⟩

/-- The underlying `K₁(R)` class of `k1TorsionOfRootOfUnity R m ζ hζ` is `ofUnits R ζ`. -/
@[simp] theorem val_k1TorsionOfRootOfUnity (R : Type*) [CommRing R] (m : ℕ) (ζ : Rˣ)
    (hζ : ζ ^ m = 1) :
    (k1TorsionOfRootOfUnity R m ζ hζ : TauCeti.AlgebraicK1 R) =
      TauCeti.AlgebraicK1.ofUnits R ζ := by
  rfl

/-- The determinant of `k1TorsionOfRootOfUnity R m ζ hζ` recovers `ζ`. -/
theorem det_k1TorsionOfRootOfUnity (R : Type*) [CommRing R] (m : ℕ) (ζ : Rˣ)
    (hζ : ζ ^ m = 1) :
    TauCeti.AlgebraicK1.det R (k1TorsionOfRootOfUnity R m ζ hζ : TauCeti.AlgebraicK1 R) = ζ :=
  TauCeti.AlgebraicK1.det_ofUnits ζ

/-- Naturality of `k1TorsionOfRootOfUnity` under ring homomorphisms. -/
@[simp] theorem map_k1TorsionOfRootOfUnity {R S : Type*} [CommRing R] [CommRing S]
    (m : ℕ) (f : R →+* S) (ζ : Rˣ) (hζ : ζ ^ m = 1) :
    k1Torsion.map m f (k1TorsionOfRootOfUnity R m ζ hζ) =
      k1TorsionOfRootOfUnity S m (Units.map f.toMonoidHom ζ) (by rw [← map_pow, hζ, map_one]) := by
  apply Subtype.ext
  exact TauCeti.AlgebraicK1.map_ofUnits f ζ

/-- The Browder–Soulé mod-`m` universal-coefficient `K₂`-group
`(K₂^M(R) / m K₂^M(R)) × K₁(R)[m]`. -/
abbrev K2Mod (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  Multiplicative (MilnorKTheory.MilnorKGroup R 2 ⧸
    (nsmulAddMonoidHom m :
      MilnorKTheory.MilnorKGroup R 2 →+ MilnorKTheory.MilnorKGroup R 2).range) ×
    k1Torsion R m

namespace K2Mod

/-- Canonical reduction homomorphism `K₂^M(R) →* K2Mod R m`. -/
noncomputable def ofMilnorK2 (R : Type*) [CommRing R] (m : ℕ) :
    Multiplicative (MilnorKTheory.MilnorKGroup R 2) →* K2Mod R m where
  toFun x := (Multiplicative.ofAdd (QuotientAddGroup.mk x.toAdd), 1)
  map_one' := rfl
  map_mul' x y := by
    apply Prod.ext
    · change Multiplicative.ofAdd (QuotientAddGroup.mk (x.toAdd + y.toAdd)) =
        Multiplicative.ofAdd (QuotientAddGroup.mk x.toAdd + QuotientAddGroup.mk y.toAdd)
      rw [QuotientAddGroup.mk_add]
    · exact (mul_one (1 : k1Torsion R m)).symm

/-- The Bockstein homomorphism `β : K2Mod R m →* K₁(R)[m]`. -/
noncomputable def bockstein (R : Type*) [CommRing R] (m : ℕ) : K2Mod R m →* k1Torsion R m :=
  MonoidHom.snd _ _

/-- The Bockstein map kills the image of `ofMilnorK2`. -/
@[simp] theorem bockstein_ofMilnorK2 (R : Type*) [CommRing R] (m : ℕ)
    (x : Multiplicative (MilnorKTheory.MilnorKGroup R 2)) :
    bockstein R m (ofMilnorK2 R m x) = 1 := by
  rfl

/-- Exactness in the middle of the universal-coefficient sequence:
`range (ofMilnorK2 R m) = ker (bockstein R m)`. -/
theorem range_ofMilnorK2_eq_ker_bockstein (R : Type*) [CommRing R] (m : ℕ) :
    (ofMilnorK2 R m).range = (bockstein R m).ker := by
  ext ⟨q, t⟩
  constructor
  · rintro ⟨x, hx⟩
    rw [MonoidHom.mem_ker, ← hx, bockstein_ofMilnorK2]
  · intro ht
    have ht1 : t = 1 := ht
    subst ht1
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q)
    refine ⟨Multiplicative.ofAdd a, Prod.ext ?_ rfl⟩
    change Multiplicative.ofAdd (QuotientAddGroup.mk a) = q
    rw [ha]; rfl

/-- Surjectivity of the Bockstein homomorphism `K2Mod R m →* K₁(R)[m]`. -/
theorem bockstein_surjective (R : Type*) [CommRing R] (m : ℕ) :
    Function.Surjective (bockstein R m) :=
  fun t => ⟨(1, t), rfl⟩

/-- Kernel of `ofMilnorK2 R m` equals the `m`-th multiples `m • K₂^M(R)`. -/
theorem ker_ofMilnorK2_eq_nsmul_range (R : Type*) [CommRing R] (m : ℕ) :
    (ofMilnorK2 R m).ker =
      ((nsmulAddMonoidHom m :
        MilnorKTheory.MilnorKGroup R 2 →+
          MilnorKTheory.MilnorKGroup R 2).toMultiplicative).range := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hx
    have hq : (QuotientAddGroup.mk x.toAdd :
        MilnorKTheory.MilnorKGroup R 2 ⧸
          (nsmulAddMonoidHom m :
            MilnorKTheory.MilnorKGroup R 2 →+ MilnorKTheory.MilnorKGroup R 2).range) = 0 :=
      congrArg (fun p : K2Mod R m => Multiplicative.toAdd p.1) hx
    rw [QuotientAddGroup.eq_zero_iff] at hq
    rcases hq with ⟨a, ha⟩
    exact ⟨Multiplicative.ofAdd a, Multiplicative.toAdd.injective ha⟩
  · rintro ⟨y, rfl⟩
    refine Prod.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    change (QuotientAddGroup.mk ((nsmulAddMonoidHom m) y.toAdd) :
        MilnorKTheory.MilnorKGroup R 2 ⧸
          (nsmulAddMonoidHom m :
            MilnorKTheory.MilnorKGroup R 2 →+ MilnorKTheory.MilnorKGroup R 2).range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨y.toAdd, rfl⟩

private noncomputable def milnorK2QuotMap {R S : Type*} [CommRing R] [CommRing S] (m : ℕ)
    (f : R →+* S) :
    (MilnorKTheory.MilnorKGroup R 2 ⧸
        (nsmulAddMonoidHom m :
          MilnorKTheory.MilnorKGroup R 2 →+ MilnorKTheory.MilnorKGroup R 2).range) →+
      (MilnorKTheory.MilnorKGroup S 2 ⧸
        (nsmulAddMonoidHom m :
          MilnorKTheory.MilnorKGroup S 2 →+ MilnorKTheory.MilnorKGroup S 2).range) :=
  QuotientAddGroup.map _ _ (MilnorKTheory.MilnorKGroup.map 2 f) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨MilnorKTheory.MilnorKGroup.map 2 f a, ?_⟩
    exact (AddMonoidHom.map_nsmul (MilnorKTheory.MilnorKGroup.map 2 f) m a).symm)

/-- Functoriality of `K2Mod` along ring homomorphisms. -/
noncomputable def map {R S : Type*} [CommRing R] [CommRing S] (m : ℕ) (f : R →+* S) :
    K2Mod R m →* K2Mod S m :=
  MonoidHom.prodMap (milnorK2QuotMap m f).toMultiplicative (k1Torsion.map m f)

/-- `K2Mod.map` preserves the identity ring homomorphism. -/
@[simp] theorem map_id (R : Type*) [CommRing R] (m : ℕ) :
    K2Mod.map m (RingHom.id R) = MonoidHom.id (K2Mod R m) := by
  apply MonoidHom.ext
  rintro ⟨q, t⟩
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change milnorK2QuotMap m (RingHom.id R) q.toAdd = q.toAdd
    induction q.toAdd using QuotientAddGroup.induction_on with
    | H a =>
      change QuotientAddGroup.mk (MilnorKTheory.MilnorKGroup.map 2 (RingHom.id R) a) =
        QuotientAddGroup.mk a
      rw [MilnorKTheory.MilnorKGroup.map_id]; rfl
  · change k1Torsion.map m (RingHom.id R) t = t
    rw [k1Torsion.map_id]; rfl

/-- `K2Mod.map` respects composition of ring homomorphisms. -/
theorem map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (m : ℕ) (g : S →+* T) (f : R →+* S) :
    K2Mod.map m (g.comp f) = (K2Mod.map m g).comp (K2Mod.map m f) := by
  apply MonoidHom.ext
  rintro ⟨q, t⟩
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change milnorK2QuotMap m (g.comp f) q.toAdd =
      milnorK2QuotMap m g (milnorK2QuotMap m f q.toAdd)
    induction q.toAdd using QuotientAddGroup.induction_on with
    | H a =>
      change QuotientAddGroup.mk (MilnorKTheory.MilnorKGroup.map 2 (g.comp f) a) =
        QuotientAddGroup.mk
          (MilnorKTheory.MilnorKGroup.map 2 g (MilnorKTheory.MilnorKGroup.map 2 f a))
      rw [MilnorKTheory.MilnorKGroup.map_comp]; rfl
  · change k1Torsion.map m (g.comp f) t = k1Torsion.map m g (k1Torsion.map m f t)
    rw [k1Torsion.map_comp]; rfl

/-- Naturality of `ofMilnorK2` with respect to `K2Mod.map`. -/
@[simp] theorem map_ofMilnorK2 {R S : Type*} [CommRing R] [CommRing S]
    (m : ℕ) (f : R →+* S) (x : Multiplicative (MilnorKTheory.MilnorKGroup R 2)) :
    K2Mod.map m f (ofMilnorK2 R m x) =
      ofMilnorK2 S m ((MilnorKTheory.MilnorKGroup.map 2 f).toMultiplicative x) := by
  exact Prod.ext rfl (map_one (k1Torsion.map m f))

/-- Naturality of the Bockstein homomorphism with respect to `K2Mod.map`. -/
@[simp] theorem bockstein_map {R S : Type*} [CommRing R] [CommRing S]
    (m : ℕ) (f : R →+* S) (β : K2Mod R m) :
    bockstein S m (K2Mod.map m f β) = k1Torsion.map m f (bockstein R m β) := by
  rfl

end K2Mod

/-- The Bott element `β_ζ ∈ K2Mod R m` attached to an `m`-th root of unity `ζ ∈ Rˣ`. -/
noncomputable def bottElement (R : Type*) [CommRing R] (m : ℕ) (ζ : Rˣ) (hζ : ζ ^ m = 1) :
    K2Mod R m :=
  (1, k1TorsionOfRootOfUnity R m ζ hζ)

/-- The Bockstein image of `bottElement R m ζ hζ` is `k1TorsionOfRootOfUnity R m ζ hζ`. -/
@[simp] theorem bockstein_bottElement (R : Type*) [CommRing R] (m : ℕ) (ζ : Rˣ)
    (hζ : ζ ^ m = 1) :
    K2Mod.bockstein R m (bottElement R m ζ hζ) = k1TorsionOfRootOfUnity R m ζ hζ := by
  rfl

/-- The determinant of the Bockstein image of `bottElement R m ζ hζ` equals `ζ`. -/
theorem det_bockstein_bottElement (R : Type*) [CommRing R] (m : ℕ) (ζ : Rˣ)
    (hζ : ζ ^ m = 1) :
    TauCeti.AlgebraicK1.det R (K2Mod.bockstein R m (bottElement R m ζ hζ) :
      TauCeti.AlgebraicK1 R) = ζ :=
  det_k1TorsionOfRootOfUnity R m ζ hζ

/-- Naturality of `bottElement` along ring homomorphisms. -/
@[simp] theorem map_bottElement {R S : Type*} [CommRing R] [CommRing S] (m : ℕ)
    (f : R →+* S) (ζ : Rˣ) (hζ : ζ ^ m = 1) :
    K2Mod.map m f (bottElement R m ζ hζ) =
      bottElement S m (Units.map f.toMonoidHom ζ) (by rw [← map_pow, hζ, map_one]) :=
  Prod.ext (map_one (K2Mod.milnorK2QuotMap m f).toMultiplicative)
    (map_k1TorsionOfRootOfUnity m f ζ hζ)

end KTheoryMod

/-! ## Section 2: Étale Chern Characters $c_{1,1}$ and $c_{1,0}$ -/

section EtaleChern

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [NeZero (p : K)]

private noncomputable def kummerTateClassHom (rs : CyclotomicRootTower K p) (n : ℕ) :
    (cyclotomicLayer rs n)ˣ →*
      Multiplicative (H1 (cyclotomicFixingSubgroup rs n)
        (TateTwist (absCyclotomicChar K p) 1 n)) where
  toFun u := Multiplicative.ofAdd (kummerTateClass rs n u)
  map_one' := by
    change Multiplicative.ofAdd (kummerTateClass rs n 1) = Multiplicative.ofAdd 0
    rw [kummerTateClass_one]
  map_mul' u v := by
    change Multiplicative.ofAdd (kummerTateClass rs n (u * v)) =
      Multiplicative.ofAdd (kummerTateClass rs n u + kummerTateClass rs n v)
    rw [kummerTateClass_mul]

/-- The degree-`(1, 1)` étale Chern character
`c_{1,1} : K₁(R) →* H¹(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(1))`
for any ring homomorphism `ι : R →+* K(ζ_{p^n})`. -/
noncomputable def k1EtaleChern11 (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) :
    TauCeti.AlgebraicK1 R →*
      Multiplicative (H1 (cyclotomicFixingSubgroup rs n)
        (TateTwist (absCyclotomicChar K p) 1 n)) :=
  (kummerTateClassHom rs n).comp ((Units.map ι.toMonoidHom).comp (TauCeti.AlgebraicK1.det R))

/-- Pointwise formula for `k1EtaleChern11`. -/
theorem k1EtaleChern11_apply (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) (x : TauCeti.AlgebraicK1 R) :
    k1EtaleChern11 rs n ι x =
      Multiplicative.ofAdd
        (kummerTateClass rs n (Units.map ι.toMonoidHom (TauCeti.AlgebraicK1.det R x))) := by
  rfl

/-- On unit classes `ofUnits R u`, `k1EtaleChern11` equals the Kummer class of `ι(u)`. -/
@[simp] theorem k1EtaleChern11_ofUnits (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) (u : Rˣ) :
    k1EtaleChern11 rs n ι (TauCeti.AlgebraicK1.ofUnits R u) =
      Multiplicative.ofAdd (kummerTateClass rs n (Units.map ι.toMonoidHom u)) := by
  rw [k1EtaleChern11_apply, TauCeti.AlgebraicK1.det_ofUnits]

/-- Functoriality of `k1EtaleChern11` along ring homomorphisms. -/
theorem k1EtaleChern11_map (rs : CyclotomicRootTower K p) (n : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ι : S →+* cyclotomicLayer rs n) (x : TauCeti.AlgebraicK1 R) :
    k1EtaleChern11 rs n ι (TauCeti.AlgebraicK1.map f x) =
      k1EtaleChern11 rs n (ι.comp f) x := by
  rw [k1EtaleChern11_apply, k1EtaleChern11_apply, TauCeti.AlgebraicK1.det_map]
  congr 2

end EtaleChern

section EtaleChern10

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

private noncomputable def tateTwistToH0 (rs : CyclotomicRootTower K p) (j : ℤ) (n : ℕ) :
    TateTwist (absCyclotomicChar K p) j n →+
      H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) j n) where
  toFun t := ⟨t, fun g => ZModTwist.ext (by
    change charScalar (tateTwistChar (absCyclotomicChar K p) j) n
      (g : AbsoluteGaloisGroup K) * t.val = t.val
    rw [charScalar_tateTwistChar_eq_one_of_mem_cyclotomicFixingSubgroup rs j n g, one_mul])⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private noncomputable def k1TorsionToKummerCoeff (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) :
    k1Torsion R (p ^ n) →* Multiplicative (KummerCoeff K (p ^ n)) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul
    ⟨Units.map ((cyclotomicLayer rs n).val.toMonoidHom.comp ι.toMonoidHom)
      (TauCeti.AlgebraicK1.det R x.1), by
      rw [mem_rootsOfUnity, ← map_pow, ← map_pow, mem_k1Torsion_iff.mp x.2, map_one, map_one]⟩)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Additive.toMul.injective
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Additive.toMul.injective
    apply Subtype.ext
    simp

/-- The degree-`(1, 0)` étale Chern character
`c_{1,0} : K2Mod R (p ^ n) →* H⁰(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(1))`
for any ring homomorphism `ι : R →+* K(ζ_{p^n})`. -/
noncomputable def k2ModEtaleChern10 (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) :
    K2Mod R (p ^ n) →*
      Multiplicative (H0 (cyclotomicFixingSubgroup rs n)
        (TateTwist (absCyclotomicChar K p) 1 n)) :=
  (((tateTwistToH0 rs 1 n).comp
      (kummerCoeffToTateTwistOne rs n).toAddMonoidHom).toMultiplicative).comp
    ((k1TorsionToKummerCoeff rs n ι).comp (K2Mod.bockstein R (p ^ n)))

/-- `k2ModEtaleChern10` vanishes on the image of `MilnorKGroup R 2`. -/
@[simp] theorem k2ModEtaleChern10_ofMilnorK2 (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (x : Multiplicative (MilnorKTheory.MilnorKGroup R 2)) :
    k2ModEtaleChern10 rs n ι (K2Mod.ofMilnorK2 R (p ^ n) x) = 1 := by
  change (((tateTwistToH0 rs 1 n).comp
    (kummerCoeffToTateTwistOne rs n).toAddMonoidHom).toMultiplicative)
    (k1TorsionToKummerCoeff rs n ι
      (K2Mod.bockstein R (p ^ n) (K2Mod.ofMilnorK2 R (p ^ n) x))) = 1
  rw [K2Mod.bockstein_ofMilnorK2, map_one, map_one]

/-- Functoriality of `k2ModEtaleChern10` along ring homomorphisms. -/
theorem k2ModEtaleChern10_map (rs : CyclotomicRootTower K p) (n : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ι : S →+* cyclotomicLayer rs n) (β : K2Mod R (p ^ n)) :
    k2ModEtaleChern10 rs n ι (K2Mod.map (p ^ n) f β) =
      k2ModEtaleChern10 rs n (ι.comp f) β := by
  unfold k2ModEtaleChern10
  simp only [MonoidHom.comp_apply, K2Mod.bockstein_map]
  congr 1
  apply Multiplicative.toAdd.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change ((ι (TauCeti.AlgebraicK1.det S
      (TauCeti.AlgebraicK1.map f (K2Mod.bockstein R (p ^ n) β).1)) :
      cyclotomicLayer rs n) : SeparableClosure K) =
    (((ι.comp f) (TauCeti.AlgebraicK1.det R (K2Mod.bockstein R (p ^ n) β).1) :
      cyclotomicLayer rs n) : SeparableClosure K)
  rw [TauCeti.AlgebraicK1.det_map]
  rfl

/-- **Bott–Chern identity**: for any `p ^ n`-th root of unity `ζ ∈ Rˣ` mapping to `rs.zeta n`,
`c_{1,0}(β_n) = ζ_{p^n}` in `H⁰(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(1))`. -/
@[simp] theorem k2ModEtaleChern10_bottElement (rs : CyclotomicRootTower K p) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (ζ : Rˣ) (hζ : ζ ^ (p ^ n) = 1)
    (hι : ((ι ζ : cyclotomicLayer rs n) : SeparableClosure K) =
      (rs.zeta n : SeparableClosure K)) :
    Multiplicative.toAdd (k2ModEtaleChern10 rs n ι (bottElement R (p ^ n) ζ hζ)) =
      tateTwistGen rs 1 n := by
  apply Subtype.ext
  rw [coe_tateTwistGen]
  cases n with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ZModTwist.ext (Subsingleton.elim _ _)
  | succ m =>
    have hp : p.Prime := Fact.out
    change kummerCoeffToTateTwistOne rs (m + 1) _ = ⟨1⟩
    rw [kummerCoeffToTateTwistOne_apply]
    refine ((kummerCoeffEquivTateTwistOne rs (m + 1)).symm.injective ?_)
    rw [AddEquiv.symm_apply_apply]
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    rw [coe_toMul_kummerCoeffEquivTateTwistOne_symm]
    have : Fact (1 < p ^ (m + 1)) := ⟨one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)⟩
    rw [ZMod.val_one, pow_one]
    change ((ι (TauCeti.AlgebraicK1.det R (TauCeti.AlgebraicK1.ofUnits R ζ)) :
      cyclotomicLayer rs (m + 1)) : SeparableClosure K) = (rs.zeta (m + 1) : SeparableClosure K)
    rw [TauCeti.AlgebraicK1.det_ofUnits]
    exact hι

end EtaleChern10

/-! ## Section 3: Iterated Cup Power and Soulé's Transfer-Chern Theorem -/

section TateTwistH0Pow

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

private noncomputable def castH0TateTwist (rs : CyclotomicRootTower K p) (n : ℕ)
    {j₁ j₂ : ℤ} (h : j₁ = j₂)
    (x : H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) j₁ n)) :
    H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) j₂ n) :=
  h ▸ x

private theorem val_coe_castH0TateTwist (rs : CyclotomicRootTower K p) (n : ℕ)
    {j₁ j₂ : ℤ} (h : j₁ = j₂)
    (x : H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) j₁ n)) :
    (castH0TateTwist rs n h x : TateTwist (absCyclotomicChar K p) j₂ n).val =
      (x : TateTwist (absCyclotomicChar K p) j₁ n).val := by
  subst h; rfl

private theorem castH0TateTwist_tateTwistGen (rs : CyclotomicRootTower K p) (n : ℕ)
    {j₁ j₂ : ℤ} (h : j₁ = j₂) :
    castH0TateTwist rs n h (tateTwistGen rs j₁ n) = tateTwistGen rs j₂ n := by
  subst h; rfl

/-- The `k`-fold iterated cup product `H⁰(U_n, (ℤ / p^n ℤ)(1)) → H⁰(U_n, (ℤ / p^n ℤ)(k))`. -/
noncomputable def tateTwistH0Pow (rs : CyclotomicRootTower K p) (n : ℕ) :
    (k : ℕ) →
      H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n) →
      H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) (k : ℤ) n)
  | 0, _ => tateTwistGen rs 0 n
  | k + 1, x =>
    castH0TateTwist rs n (Nat.cast_succ k).symm
      (explicitCup00 (cyclotomicFixingSubgroup rs n)
        (TateTwist (absCyclotomicChar K p) (k : ℤ) n)
        (TateTwist (absCyclotomicChar K p) 1 n)
        (TateTwist (absCyclotomicChar K p) ((k : ℤ) + 1) n)
        (tateTwistPairing (absCyclotomicChar K p) (k : ℤ) 1 n)
        (fun g => tateTwistPairing_smul (absCyclotomicChar K p) (k : ℤ) 1 n g)
        (tateTwistH0Pow rs n k x) x)

/-- On underlying residues in `ZMod (p ^ n)`, `tateTwistH0Pow rs n k x` is the `k`-th power. -/
@[simp] theorem val_coe_tateTwistH0Pow (rs : CyclotomicRootTower K p) (n k : ℕ)
    (x : H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n)) :
    (tateTwistH0Pow rs n k x : TateTwist (absCyclotomicChar K p) (k : ℤ) n).val =
      (x : TateTwist (absCyclotomicChar K p) 1 n).val ^ k := by
  induction k with
  | zero =>
    rw [tateTwistH0Pow, coe_tateTwistGen, pow_zero]
  | succ k ih =>
    rw [tateTwistH0Pow, val_coe_castH0TateTwist, coe_explicitCup00, val_tateTwistPairing, ih,
      pow_succ]

/-- Iterated cup power of `tateTwistGen rs 1 n` yields `tateTwistGen rs k n`. -/
@[simp] theorem tateTwistH0Pow_tateTwistGen (rs : CyclotomicRootTower K p) (n k : ℕ) :
    tateTwistH0Pow rs n k (tateTwistGen rs 1 n) = tateTwistGen rs (k : ℤ) n := by
  apply Subtype.ext
  apply ZModTwist.ext
  rw [val_coe_tateTwistH0Pow, coe_tateTwistGen, coe_tateTwistGen]
  exact one_pow k

/-- The `0`-th cup power is constantly `tateTwistGen rs 0 n`. -/
@[simp] theorem tateTwistH0Pow_zero (rs : CyclotomicRootTower K p) (n : ℕ)
    (x : H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n)) :
    tateTwistH0Pow rs n 0 x = tateTwistGen rs 0 n := by
  rfl

/-- The `1`-st cup power is the identity on `H⁰(U_n, (ℤ / p^n ℤ)(1))`. -/
@[simp] theorem tateTwistH0Pow_one (rs : CyclotomicRootTower K p) (n : ℕ)
    (x : H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n)) :
    tateTwistH0Pow rs n 1 x = x := by
  apply Subtype.ext
  apply ZModTwist.ext
  rw [val_coe_tateTwistH0Pow, pow_one]

end TateTwistH0Pow

section SouleChernTransfer

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [NeZero (p : K)]

/-- Soulé's degree-`(i, 1)` étale Chern character on product symbols `x ⋆ β^{i - 1}` at level `n`,
landing in `H¹(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(i))`. -/
noncomputable def souleChernProduct (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (x : TauCeti.AlgebraicK1 R) (β : K2Mod R (p ^ n)) :
    H1 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) (i : ℤ) n) :=
  explicitCup10 (cyclotomicFixingSubgroup rs n)
    (TateTwist (absCyclotomicChar K p) 1 n)
    (TateTwist (absCyclotomicChar K p) ((i : ℤ) - 1) n)
    (TateTwist (absCyclotomicChar K p) (i : ℤ) n)
    (tateTwistPairingOneSub (absCyclotomicChar K p) (i : ℤ) n)
    (continuous_tateTwistPairingOneSub (absCyclotomicChar K p) (i : ℤ) n)
    (fun g => tateTwistPairingOneSub_smul (absCyclotomicChar K p) (i : ℤ) n g)
    (k1EtaleChern11 rs n ι x).toAdd
    (castH0TateTwist rs n (by omega : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1)
      (tateTwistH0Pow rs n (i - 1) (k2ModEtaleChern10 rs n ι β).toAdd))

/-- `souleChernProduct` converts multiplication in `K₁(R)` into addition in cohomology. -/
theorem souleChernProduct_mul_left (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (x y : TauCeti.AlgebraicK1 R) (β : K2Mod R (p ^ n)) :
    souleChernProduct rs i hi n ι (x * y) β =
      souleChernProduct rs i hi n ι x β + souleChernProduct rs i hi n ι y β := by
  unfold souleChernProduct
  rw [map_mul, toAdd_mul, map_add, AddMonoidHom.add_apply]

/-- `souleChernProduct` vanishes when the `K₁` factor is `1`. -/
@[simp] theorem souleChernProduct_one_left (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i)
    (n : ℕ) {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) (β : K2Mod R (p ^ n)) :
    souleChernProduct rs i hi n ι 1 β = 0 := by
  unfold souleChernProduct
  rw [map_one, toAdd_one, map_zero, AddMonoidHom.zero_apply]

/-- Functoriality of `souleChernProduct` along ring homomorphisms. -/
theorem souleChernProduct_map (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ι : S →+* cyclotomicLayer rs n) (x : TauCeti.AlgebraicK1 R) (β : K2Mod R (p ^ n)) :
    souleChernProduct rs i hi n ι (TauCeti.AlgebraicK1.map f x) (K2Mod.map (p ^ n) f β) =
      souleChernProduct rs i hi n (ι.comp f) x β := by
  unfold souleChernProduct
  rw [k1EtaleChern11_map, k2ModEtaleChern10_map]

/-- Evaluating `souleChernProduct` on `(ofUnits u, bottElement ζ)` recovers
`kummerTwistClass`. -/
theorem souleChernProduct_ofUnits_bottElement (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i)
    (n : ℕ) {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) (u : Rˣ)
    (ζ : Rˣ) (hζ : ζ ^ (p ^ n) = 1)
    (hι : ((ι ζ : cyclotomicLayer rs n) : SeparableClosure K) =
      (rs.zeta n : SeparableClosure K)) :
    souleChernProduct rs i hi n ι (TauCeti.AlgebraicK1.ofUnits R u)
        (bottElement R (p ^ n) ζ hζ) =
      kummerTwistClass rs (i : ℤ) n (Units.map ι.toMonoidHom u) := by
  unfold souleChernProduct
  rw [k1EtaleChern11_ofUnits, toAdd_ofAdd, k2ModEtaleChern10_bottElement rs n ι ζ hζ hι,
    tateTwistH0Pow_tateTwistGen, castH0TateTwist_tateTwistGen, kummerTwistClass_def]

/-- Soulé's transferred étale Chern character
`c_{i,1}(N_{K(ζ_{p^n})/K}(x ⋆ β^{i - 1})) ∈ H¹(G_K, (ℤ / p^n ℤ)(i))`. -/
noncomputable def souleChernTransfer (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (x : TauCeti.AlgebraicK1 R) (β : K2Mod R (p ^ n)) :
    H1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) (i : ℤ) n) :=
  explicitCor1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) (i : ℤ) n)
    (cyclotomicFixingSubgroup rs n) (isOpen_cyclotomicFixingSubgroup rs n)
    (souleChernProduct rs i hi n ι x β)

/-- `souleChernTransfer` converts multiplication in `K₁(R)` into addition in `H¹(G_K, -)`. -/
theorem souleChernTransfer_mul_left (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (x y : TauCeti.AlgebraicK1 R) (β : K2Mod R (p ^ n)) :
    souleChernTransfer rs i hi n ι (x * y) β =
      souleChernTransfer rs i hi n ι x β + souleChernTransfer rs i hi n ι y β := by
  unfold souleChernTransfer
  rw [souleChernProduct_mul_left, map_add]

/-- `souleChernTransfer` vanishes when the `K₁` factor is `1`. -/
@[simp] theorem souleChernTransfer_one_left (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i)
    (n : ℕ) {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n) (β : K2Mod R (p ^ n)) :
    souleChernTransfer rs i hi n ι 1 β = 0 := by
  unfold souleChernTransfer
  rw [souleChernProduct_one_left, map_zero]

/-- Functoriality of `souleChernTransfer` along ring homomorphisms. -/
theorem souleChernTransfer_map (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ι : S →+* cyclotomicLayer rs n) (x : TauCeti.AlgebraicK1 R) (β : K2Mod R (p ^ n)) :
    souleChernTransfer rs i hi n ι (TauCeti.AlgebraicK1.map f x) (K2Mod.map (p ^ n) f β) =
      souleChernTransfer rs i hi n (ι.comp f) x β := by
  unfold souleChernTransfer
  rw [souleChernProduct_map]

/-- **Soulé's K-theory lifting theorem**: for `1 ≤ i`, any unit `u ∈ Rˣ`, and any `p ^ n`-th
root of unity `ζ ∈ Rˣ` mapping to `rs.zeta n`, the transferred étale Chern character of
`(ofUnits R u, bottElement R (p ^ n) ζ hζ)` equals the level-`n` Soulé class of `ι(u)`. -/
theorem souleChernTransfer_ofUnits_bottElement (rs : CyclotomicRootTower K p) (i : ℕ)
    (hi : 1 ≤ i) (n : ℕ) {R : Type*} [CommRing R] (ι : R →+* cyclotomicLayer rs n)
    (u : Rˣ) (ζ : Rˣ) (hζ : ζ ^ (p ^ n) = 1)
    (hι : ((ι ζ : cyclotomicLayer rs n) : SeparableClosure K) =
      (rs.zeta n : SeparableClosure K)) :
    souleChernTransfer rs i hi n ι (TauCeti.AlgebraicK1.ofUnits R u)
        (bottElement R (p ^ n) ζ hζ) =
      souleClassLevel rs (i : ℤ) n (Units.map ι.toMonoidHom u) := by
  unfold souleChernTransfer
  rw [souleChernProduct_ofUnits_bottElement rs i hi n ι u ζ hζ hι, souleClassLevel_def]

end SouleChernTransfer

/-! ## Section 4: $S_p$-Localization of Cyclotomic Layers and Concrete Lifting Witness -/

section NumberFieldLifting

/-- Canonical embedding `𝓞_L[1/p] →+* L` from the `S_p`-localization into a number field `L`. -/
noncomputable def spLocToField (L : Type*) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime] :
    Localization.Away (p : 𝓞 L) →+* L :=
  IsLocalization.Away.lift (p : 𝓞 L) (g := algebraMap (𝓞 L) L) (isUnit_iff_ne_zero.mpr (by
    have hp : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simpa only [map_natCast] using hp))

/-- `spLocToField L p` agrees with the canonical inclusion on `𝓞 L`. -/
@[simp] theorem spLocToField_algebraMap (L : Type*) [Field L] [NumberField L] (p : ℕ)
    [Fact p.Prime] (x : 𝓞 L) :
    spLocToField L p (algebraMap (𝓞 L) (Localization.Away (p : 𝓞 L)) x) = (x : L) :=
  IsLocalization.Away.lift_eq (p : 𝓞 L) (hg := _) x

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

/-- Each cyclotomic layer `K(ζ_{p^n})` of a number field `K` is again a number field. -/
noncomputable instance numberField_cyclotomicLayer [NumberField K]
    (rs : CyclotomicRootTower K p) (n : ℕ) : NumberField (cyclotomicLayer rs n) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap K (cyclotomicLayer rs n)).injective
  to_finiteDimensional := Module.Finite.trans K (cyclotomicLayer rs n)

/-- The primitive `p ^ n`-th root of unity `rs.zeta n` viewed in `𝓞 (cyclotomicLayer rs n)`. -/
noncomputable def zetaRingOfIntegers (rs : CyclotomicRootTower K p) (n : ℕ) :
    𝓞 (cyclotomicLayer rs n) :=
  ⟨⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩, by
    have hpow : (⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩ :
        cyclotomicLayer rs n) ^ (p ^ n) = 1 := by
      apply Subtype.ext
      change (rs.zeta n : SeparableClosure K) ^ (p ^ n) = 1
      rw [← Units.val_pow_eq_pow_val, (rs.isPrimitiveRoot n).pow_eq_one, Units.val_one]
    refine ⟨Polynomial.X ^ (p ^ n) - 1,
      Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n (Fact.out : p.Prime).ne_zero), ?_⟩
    simp [hpow]⟩

/-- Underlying value of `zetaRingOfIntegers rs n` in `SeparableClosure K`. -/
@[simp] theorem coe_zetaRingOfIntegers (rs : CyclotomicRootTower K p) (n : ℕ) :
    ((zetaRingOfIntegers rs n : cyclotomicLayer rs n) : SeparableClosure K) =
      (rs.zeta n : SeparableClosure K) := by
  rfl

/-- `zetaRingOfIntegers rs n` is a primitive `p ^ n`-th root of unity in
`𝓞 (cyclotomicLayer rs n)`. -/
theorem isPrimitiveRoot_zetaRingOfIntegers (rs : CyclotomicRootTower K p)
    (n : ℕ) : IsPrimitiveRoot (zetaRingOfIntegers rs n) (p ^ n) := by
  have hprim : IsPrimitiveRoot (rs.zeta n : SeparableClosure K) (p ^ n) :=
    (IsPrimitiveRoot.coe_units_iff).mpr (rs.isPrimitiveRoot n)
  let f : 𝓞 (cyclotomicLayer rs n) →+* SeparableClosure K :=
    (cyclotomicLayer rs n).val.toRingHom.comp (algebraMap (𝓞 (cyclotomicLayer rs n)) _)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (RingOfIntegers.coe_injective (K := cyclotomicLayer rs n))
  exact hprim.of_map_of_injective (f := f.toMonoidHom) hf

/-- The primitive `p ^ n`-th root of unity `rs.zeta n` as a unit in
`Localization.Away (p : 𝓞 (cyclotomicLayer rs n))`. -/
noncomputable def zetaSpLocUnit (rs : CyclotomicRootTower K p) (n : ℕ) :
    (Localization.Away (p : 𝓞 (cyclotomicLayer rs n)))ˣ :=
  Units.map (algebraMap (𝓞 (cyclotomicLayer rs n))
      (Localization.Away (p : 𝓞 (cyclotomicLayer rs n)))).toMonoidHom
    ((isPrimitiveRoot_zetaRingOfIntegers rs n).isUnit
      (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).unit

/-- `zetaSpLocUnit rs n` is a `p ^ n`-th root of unity in the `S_p`-localization. -/
theorem zetaSpLocUnit_pow_eq_one (rs : CyclotomicRootTower K p) (n : ℕ) :
    zetaSpLocUnit rs n ^ (p ^ n) = 1 := by
  apply Units.ext
  change (algebraMap (𝓞 (cyclotomicLayer rs n))
    (Localization.Away (p : 𝓞 (cyclotomicLayer rs n))) (zetaRingOfIntegers rs n)) ^ (p ^ n) = 1
  rw [← map_pow, (isPrimitiveRoot_zetaRingOfIntegers rs n).pow_eq_one, map_one]

/-- Under `spLocToField`, `zetaSpLocUnit rs n` maps to `rs.zeta n`. -/
@[simp] theorem spLocToField_zetaSpLocUnit [NumberField K] (rs : CyclotomicRootTower K p)
    (n : ℕ) :
    ((spLocToField (cyclotomicLayer rs n) p (zetaSpLocUnit rs n) :
        cyclotomicLayer rs n) : SeparableClosure K) = (rs.zeta n : SeparableClosure K) := by
  change ((spLocToField (cyclotomicLayer rs n) p
    (algebraMap (𝓞 (cyclotomicLayer rs n)) _ (zetaRingOfIntegers rs n)) :
      cyclotomicLayer rs n) : SeparableClosure K) = (rs.zeta n : SeparableClosure K)
  rw [spLocToField_algebraMap, coe_zetaRingOfIntegers]

/-- The canonical Bott element in
`K2Mod (Localization.Away (p : 𝓞 (cyclotomicLayer rs n))) (p ^ n)`. -/
noncomputable def cyclotomicBottElement (rs : CyclotomicRootTower K p) (n : ℕ) :
    K2Mod (Localization.Away (p : 𝓞 (cyclotomicLayer rs n))) (p ^ n) :=
  bottElement _ (p ^ n) (zetaSpLocUnit rs n) (zetaSpLocUnit_pow_eq_one rs n)

/-- **Image membership theorem for $S_p$-units**: for every number field `K`, `1 ≤ i`, `n : ℕ`,
and `S_p`-unit `u ∈ 𝓞_{K(ζ_{p^n})}[1/p]ˣ`, the Soulé class `souleClassLevel rs i n u` lies in
the image of `souleChernTransfer`, realized by `(ofUnits u, cyclotomicBottElement rs n)`. -/
theorem souleClassLevel_mem_range_souleChernTransfer [NumberField K]
    (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ)
    (u : (Localization.Away (p : 𝓞 (cyclotomicLayer rs n)))ˣ) :
    ∃ (x : TauCeti.AlgebraicK1 (Localization.Away (p : 𝓞 (cyclotomicLayer rs n))))
      (β : K2Mod (Localization.Away (p : 𝓞 (cyclotomicLayer rs n))) (p ^ n)),
      souleChernTransfer rs i hi n (spLocToField (cyclotomicLayer rs n) p) x β =
        souleClassLevel rs (i : ℤ) n
          (Units.map (spLocToField (cyclotomicLayer rs n) p).toMonoidHom u) :=
  ⟨TauCeti.AlgebraicK1.ofUnits _ u, cyclotomicBottElement rs n,
    souleChernTransfer_ofUnits_bottElement rs i hi n
      (spLocToField (cyclotomicLayer rs n) p) u (zetaSpLocUnit rs n)
      (zetaSpLocUnit_pow_eq_one rs n) (spLocToField_zetaSpLocUnit rs n)⟩

/-- Explicit K-theory lifting of the Soulé class of a circular `S_p`-unit `1 - ζ_{p^n}^a`. -/
theorem souleChernTransfer_circularSpUnit [NumberField K]
    (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) {n a : ℕ} (hn : 1 ≤ n)
    (ha : Nat.Coprime a p) :
    let u := circularSpUnit (Fact.out : p.Prime) hn (isPrimitiveRoot_zetaRingOfIntegers rs n) ha
    souleChernTransfer rs i hi n (spLocToField (cyclotomicLayer rs n) p)
        (TauCeti.AlgebraicK1.ofUnits _ u) (cyclotomicBottElement rs n) =
      souleClassLevel rs (i : ℤ) n
        (Units.map (spLocToField (cyclotomicLayer rs n) p).toMonoidHom u) :=
  souleChernTransfer_ofUnits_bottElement rs i hi n
    (spLocToField (cyclotomicLayer rs n) p) _ (zetaSpLocUnit rs n)
    (zetaSpLocUnit_pow_eq_one rs n) (spLocToField_zetaSpLocUnit rs n)

private theorem spLocToField_circularSpUnit_one [NumberField K]
    (rs : CyclotomicRootTower K p) {n : ℕ} (hn : 1 ≤ n) :
    let u := circularSpUnit (Fact.out : p.Prime) hn (isPrimitiveRoot_zetaRingOfIntegers rs n)
      (Nat.coprime_one_left p)
    ((spLocToField (cyclotomicLayer rs n) p
        (u : Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))) :
          cyclotomicLayer rs n) : SeparableClosure K) =
      1 - (rs.zeta n : SeparableClosure K) := by
  intro u
  rw [coe_circularSpUnit, spLocToField_algebraMap]
  simp only [pow_one, map_sub, map_one]
  rfl

private theorem k2ModEtaleChern10_cyclotomicBottElement [NumberField K]
    (rs : CyclotomicRootTower K p) (n : ℕ) :
    Multiplicative.toAdd (k2ModEtaleChern10 rs n (spLocToField (cyclotomicLayer rs n) p)
      (cyclotomicBottElement rs n)) = tateTwistGen rs 1 n :=
  k2ModEtaleChern10_bottElement rs n (spLocToField (cyclotomicLayer rs n) p)
    (zetaSpLocUnit rs n) (zetaSpLocUnit_pow_eq_one rs n) (spLocToField_zetaSpLocUnit rs n)

private theorem witness_souleChernLifting_of_rs [NumberField K]
    (rs : CyclotomicRootTower K p) (i : ℕ) (hi : 1 ≤ i) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (u : (Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n)))ˣ)
      (β : K2Mod (Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))) (p ^ n)),
      ((spLocToField (cyclotomicLayer rs n) p
          (u : Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))) :
            cyclotomicLayer rs n) : SeparableClosure K) =
        1 - (rs.zeta n : SeparableClosure K) ∧
      Multiplicative.toAdd (k2ModEtaleChern10 rs n (spLocToField (cyclotomicLayer rs n) p) β) =
        tateTwistGen rs 1 n ∧
      souleChernTransfer rs i hi n (spLocToField (cyclotomicLayer rs n) p)
          (TauCeti.AlgebraicK1.ofUnits _ u) β =
        souleClassLevel rs (i : ℤ) n
          (Units.map (spLocToField (cyclotomicLayer rs n) p).toMonoidHom u) :=
  ⟨circularSpUnit (Fact.out : p.Prime) hn (isPrimitiveRoot_zetaRingOfIntegers rs n)
      (Nat.coprime_one_left p),
    cyclotomicBottElement rs n,
    spLocToField_circularSpUnit_one rs hn,
    k2ModEtaleChern10_cyclotomicBottElement rs n,
    souleChernTransfer_circularSpUnit rs i hi hn (Nat.coprime_one_left p)⟩

/-- Concrete non-vacuity witness over `ℚ` at `p = 5`, `i = 3`, `n = 1`: instantiates
`Localization.Away ((5 : ℕ) : 𝓞 (cyclotomicLayer rs 1))`, the circular `S_5`-unit `1 - ζ_5`, and
the Bott element `β₁`, verifying `c_{1,0}(β₁) = ζ_5` and Soulé's transfer-Chern lifting. -/
theorem witness_souleChernLifting_rat_p5_i3 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (rs : CyclotomicRootTower ℚ 5)
      (u : (Localization.Away ((5 : ℕ) : 𝓞 (cyclotomicLayer rs 1)))ˣ)
      (β : K2Mod (Localization.Away ((5 : ℕ) : 𝓞 (cyclotomicLayer rs 1))) (5 ^ 1)),
      ((spLocToField (cyclotomicLayer rs 1) 5
          (u : Localization.Away ((5 : ℕ) : 𝓞 (cyclotomicLayer rs 1))) :
            cyclotomicLayer rs 1) : SeparableClosure ℚ) =
        1 - (rs.zeta 1 : SeparableClosure ℚ) ∧
      Multiplicative.toAdd (k2ModEtaleChern10 rs 1 (spLocToField (cyclotomicLayer rs 1) 5) β) =
        tateTwistGen rs 1 1 ∧
      souleChernTransfer rs 3 (by decide) 1 (spLocToField (cyclotomicLayer rs 1) 5)
          (TauCeti.AlgebraicK1.ofUnits _ u) β =
        souleClassLevel rs ((3 : ℕ) : ℤ) 1
          (Units.map (spLocToField (cyclotomicLayer rs 1) 5).toMonoidHom u) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let rs : CyclotomicRootTower ℚ 5 := Classical.choice (CyclotomicRootTower.exists ℚ 5)
  exact ⟨rs, witness_souleChernLifting_of_rs rs 3 (by decide) 1 le_rfl⟩

end NumberFieldLifting

end NumberField.CyclotomicSoule
