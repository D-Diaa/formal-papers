module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.UnstableAlgebra.Defs

/-!
# Sub-Unstable-Algebras and Their Complete Lattice

Building on `PaperLib.AlgebraicTopology.SteenrodAlgebra.UnstableAlgebra.Defs`, this module
develops the subobject lattice of unstable algebras over the mod-$p$ Steenrod algebra:
1. `AlgebraicTopology.SubUnstableAlgebra` forming a `CompleteLattice` under degreewise submodule
   inclusion, with induced objects `toObj`, monomorphic inclusions `subtype` and `inclusion`,
   pullbacks `comap`, pushforwards `map`, Galois connection `gc_map_comap`, factorization
   `codRestrict`, generated sub-unstable-algebras `span`, and suprema of morphism images
   `iSupRange`.
2. Explicit `[Nontrivial]` proper sub-unstable-algebra witness
   `AlgebraicTopology.evenSubUnstableAlgebra` inside
   `AlgebraicTopology.UnstableAlgebraCat.classifyingCohomology` (`⊥ < evenSubUnstableAlgebra p < ⊤`
   and `¬ IsIso (evenSubUnstableAlgebra p).subtype`).

## Main declarations

- `AlgebraicTopology.SubUnstableAlgebra`,
  `AlgebraicTopology.SubUnstableAlgebra.instCompleteLattice`,
  `AlgebraicTopology.SubUnstableAlgebra.toObj`, `AlgebraicTopology.SubUnstableAlgebra.subtype`,
  `AlgebraicTopology.SubUnstableAlgebra.comap`, `AlgebraicTopology.SubUnstableAlgebra.map`,
  `AlgebraicTopology.SubUnstableAlgebra.gc_map_comap`,
  `AlgebraicTopology.SubUnstableAlgebra.codRestrict`, `AlgebraicTopology.SubUnstableAlgebra.span`,
  `AlgebraicTopology.SubUnstableAlgebra.iSupRange`: complete lattice of sub-unstable-algebras,
  functorial operations, spans, and range suprema.
- `AlgebraicTopology.evenSubUnstableAlgebra`, `AlgebraicTopology.bot_lt_evenSubUnstableAlgebra`,
  `AlgebraicTopology.evenSubUnstableAlgebra_lt_top`,
  `AlgebraicTopology.not_isIso_subtype_evenSubUnstableAlgebra`: `[Nontrivial]` proper subobject
  witnesses.
-/

@[expose] public section

namespace AlgebraicTopology

open CategoryTheory

/-! ### Part 1: Sub-Unstable-Algebras and Their Complete Lattice -/

section SubUnstableAlgebras

universe u

/-- A sub-unstable-algebra $K \subseteq A$ of an object `A : UnstableAlgebraCat p`: a degreewise
$\mathbb{Z}/p\mathbb{Z}$-submodule containing $1 \in A_0$ and closed under homogeneous cup
multiplication, Steenrod reduced powers, and Bockstein differentials. -/
@[ext]
structure SubUnstableAlgebra (p : ℕ) (A : UnstableAlgebraCat.{u} p) : Type u where
  /-- Degree-$n$ homogeneous $\mathbb{Z}/p\mathbb{Z}$-submodule $K_n \subseteq A_n$. -/
  submodule : ∀ n : ℕ, Submodule (ZMod p) (A.carrier n)
  /-- Membership of the degree-$0$ multiplicative identity in $K_0$. -/
  one_mem' : (GradedMonoid.GOne.one : A.carrier 0) ∈ submodule 0
  /-- Closure under homogeneous cup multiplication. -/
  mul_mem' : ∀ {m n : ℕ} {x : A.carrier m} {y : A.carrier n},
    x ∈ submodule m → y ∈ submodule n →
      DirectSum.gMulHom A.carrier x y ∈ submodule (m + n)
  /-- Closure under all Steenrod reduced power operations $\mathcal{P}^k_n$. -/
  reducedPower_mem' : ∀ (k : ℕ) {n : ℕ} {x : A.carrier n},
    x ∈ submodule n → reducedPower (p := p) k n x ∈ submodule (n + 2 * k * (p - 1))
  /-- Closure under all Bockstein differentials $d_{1,n}$. -/
  bockstein_mem' : ∀ {n : ℕ} {x : A.carrier n},
    x ∈ submodule n → bockstein (p := p) n x ∈ submodule (n + 1)

namespace SubUnstableAlgebra

variable {p : ℕ} {A B : UnstableAlgebraCat.{u} p}

theorem one_mem (K : SubUnstableAlgebra p A) :
    (GradedMonoid.GOne.one : A.carrier 0) ∈ K.submodule 0 :=
  K.one_mem'

theorem mul_mem (K : SubUnstableAlgebra p A) {m n : ℕ} {x : A.carrier m} {y : A.carrier n}
    (hx : x ∈ K.submodule m) (hy : y ∈ K.submodule n) :
    DirectSum.gMulHom A.carrier x y ∈ K.submodule (m + n) :=
  K.mul_mem' hx hy

theorem reducedPower_mem (K : SubUnstableAlgebra p A) (k : ℕ) {n : ℕ} {x : A.carrier n}
    (hx : x ∈ K.submodule n) :
    reducedPower (p := p) k n x ∈ K.submodule (n + 2 * k * (p - 1)) :=
  K.reducedPower_mem' k hx

theorem bockstein_mem (K : SubUnstableAlgebra p A) {n : ℕ} {x : A.carrier n}
    (hx : x ∈ K.submodule n) :
    bockstein (p := p) n x ∈ K.submodule (n + 1) :=
  K.bockstein_mem' hx

lemma eq_rec_mem (K : SubUnstableAlgebra p A) {m n : ℕ} (h : m = n) {x : A.carrier m}
    (hx : x ∈ K.submodule m) : (h ▸ x) ∈ K.submodule n := by
  subst h
  exact hx

theorem gCupPow_mem (K : SubUnstableAlgebra p A) {n : ℕ} {x : A.carrier n}
    (hx : x ∈ K.submodule n) (r : ℕ) :
    gCupPow n x r ∈ K.submodule (n + n * r) := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [gCupPow_succ]
    exact K.eq_rec_mem (cupPowDegree_eq n r) (K.mul_mem ih hx)

/-- Top sub-unstable-algebra of `A`. -/
instance instTop : Top (SubUnstableAlgebra p A) where
  top :=
    { submodule := fun _ ↦ ⊤
      one_mem' := Submodule.mem_top
      mul_mem' := fun _ _ ↦ Submodule.mem_top
      reducedPower_mem' := fun _ {_ _} _ ↦ Submodule.mem_top
      bockstein_mem' := fun _ ↦ Submodule.mem_top }

@[simp, grind =]
lemma top_submodule (n : ℕ) : (⊤ : SubUnstableAlgebra p A).submodule n = ⊤ := rfl

/-- Binary intersection of sub-unstable-algebras. -/
instance instMin : Min (SubUnstableAlgebra p A) where
  min K₁ K₂ :=
    { submodule := fun n ↦ K₁.submodule n ⊓ K₂.submodule n
      one_mem' := ⟨K₁.one_mem, K₂.one_mem⟩
      mul_mem' := fun hx hy ↦ ⟨K₁.mul_mem hx.1 hy.1, K₂.mul_mem hx.2 hy.2⟩
      reducedPower_mem' := fun k {_ _} hx ↦
        ⟨K₁.reducedPower_mem k hx.1, K₂.reducedPower_mem k hx.2⟩
      bockstein_mem' := fun hx ↦ ⟨K₁.bockstein_mem hx.1, K₂.bockstein_mem hx.2⟩ }

/-- Arbitrary intersection of sub-unstable-algebras. -/
instance instInfSet : InfSet (SubUnstableAlgebra p A) where
  sInf S :=
    { submodule := fun n ↦ ⨅ K ∈ S, K.submodule n
      one_mem' := by
        simp only [Submodule.mem_iInf]
        exact fun K _ ↦ K.one_mem
      mul_mem' := fun hx hy ↦ by
        simp only [Submodule.mem_iInf] at hx hy ⊢
        exact fun K hK ↦ K.mul_mem (hx K hK) (hy K hK)
      reducedPower_mem' := fun k {_ _} hx ↦ by
        simp only [Submodule.mem_iInf] at hx ⊢
        exact fun K hK ↦ K.reducedPower_mem k (hx K hK)
      bockstein_mem' := fun hx ↦ by
        simp only [Submodule.mem_iInf] at hx ⊢
        exact fun K hK ↦ K.bockstein_mem (hx K hK) }

@[simp, grind =]
lemma sInf_submodule (S : Set (SubUnstableAlgebra p A)) (n : ℕ) :
    (sInf S).submodule n = ⨅ K ∈ S, K.submodule n := rfl

/-- Complete lattice structure on `SubUnstableAlgebra p A` ordered by degreewise submodule
inclusion. -/
instance instCompleteLattice : CompleteLattice (SubUnstableAlgebra p A) :=
  let instPO : PartialOrder (SubUnstableAlgebra p A) :=
    PartialOrder.lift SubUnstableAlgebra.submodule fun _ _ h ↦ SubUnstableAlgebra.ext h
  { completeLatticeOfInf (SubUnstableAlgebra p A)
      (fun _ ↦ ⟨fun K hK _ ↦ iInf₂_le K hK, fun _ hL n ↦ le_iInf₂ fun _ hK ↦ hL hK n⟩) with
    toPartialOrder := instPO
    top := ⊤
    le_top := fun _ _ _ _ ↦ Submodule.mem_top
    inf := (· ⊓ ·)
    inf_le_left := fun _ _ _ ↦ inf_le_left
    inf_le_right := fun _ _ _ ↦ inf_le_right
    le_inf := fun _ _ _ h₁ h₂ n ↦ le_inf (h₁ n) (h₂ n) }

@[grind =]
lemma le_def {K₁ K₂ : SubUnstableAlgebra p A} :
    K₁ ≤ K₂ ↔ ∀ n, K₁.submodule n ≤ K₂.submodule n := Iff.rfl

@[simp, grind =]
lemma inf_submodule (K₁ K₂ : SubUnstableAlgebra p A) (n : ℕ) :
    (K₁ ⊓ K₂).submodule n = K₁.submodule n ⊓ K₂.submodule n := rfl

section InducedObject

variable (K : SubUnstableAlgebra p A)

/-- Graded carrier of `K : SubUnstableAlgebra p A`. -/
@[implicit_reducible]
def Carrier (n : ℕ) : Type u := K.submodule n

instance instAddCommGroupCarrier (n : ℕ) : AddCommGroup (K.Carrier n) :=
  inferInstanceAs (AddCommGroup (K.submodule n))

instance instModuleCarrier (n : ℕ) : Module (ZMod p) (K.Carrier n) :=
  inferInstanceAs (Module (ZMod p) (K.submodule n))

instance instGOneCarrier : GradedMonoid.GOne K.Carrier where
  one := ⟨GradedMonoid.GOne.one, K.one_mem⟩

instance instGNonUnitalNonAssocSemiringCarrier :
    DirectSum.GNonUnitalNonAssocSemiring K.Carrier where
  mul x y := ⟨DirectSum.gMulHom A.carrier x.1 y.1, K.mul_mem x.2 y.2⟩
  mul_zero a := Subtype.ext (map_zero (DirectSum.gMulHom A.carrier a.1))
  zero_mul b := Subtype.ext (map_zero ((DirectSum.gMulHom A.carrier).flip b.1))
  mul_add a b c := Subtype.ext (map_add (DirectSum.gMulHom A.carrier a.1) b.1 c.1)
  add_mul a b c := Subtype.ext (map_add ((DirectSum.gMulHom A.carrier).flip c.1) a.1 b.1)

private lemma mk_eq_of_val_eq {u' v' : ℕ} {x : K.Carrier u'} {y : K.Carrier v'}
    (h : GradedMonoid.mk u' x.1 = GradedMonoid.mk v' y.1) :
    GradedMonoid.mk u' x = GradedMonoid.mk v' y := by
  obtain ⟨hdeg, hval⟩ := Sigma.mk.inj h
  subst hdeg
  exact congrArg (GradedMonoid.mk u') (Subtype.ext (eq_of_heq hval))

instance instGMonoidCarrier : GradedMonoid.GMonoid K.Carrier where
  one_mul := by
    rintro ⟨n, x⟩
    exact mk_eq_of_val_eq K (one_mul (GradedMonoid.mk n x.1))
  mul_one := by
    rintro ⟨m, x⟩
    exact mk_eq_of_val_eq K (mul_one (GradedMonoid.mk m x.1))
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    exact mk_eq_of_val_eq K (mul_assoc (GradedMonoid.mk i x.1) ⟨j, y.1⟩ ⟨k, z.1⟩)

lemma natCast_mem_zero : ∀ k : ℕ,
    (DirectSum.GSemiring.natCast k : A.carrier 0) ∈ K.submodule 0
  | 0 => by
    rw [DirectSum.GSemiring.natCast_zero]
    exact (K.submodule 0).zero_mem
  | k + 1 => by
    rw [DirectSum.GSemiring.natCast_succ]
    exact (K.submodule 0).add_mem (natCast_mem_zero k) K.one_mem

lemma intCast_mem_zero : ∀ z : ℤ,
    (DirectSum.GRing.intCast z : A.carrier 0) ∈ K.submodule 0
  | Int.ofNat k => by
    change DirectSum.GRing.intCast (k : ℤ) ∈ K.submodule 0
    rw [DirectSum.GRing.intCast_ofNat]
    exact natCast_mem_zero K k
  | Int.negSucc k => by
    rw [DirectSum.GRing.intCast_negSucc_ofNat]
    exact (K.submodule 0).neg_mem (natCast_mem_zero K (k + 1))

instance instGRingCarrier : DirectSum.GRing K.Carrier where
  natCast k := ⟨DirectSum.GSemiring.natCast k, K.natCast_mem_zero k⟩
  natCast_zero := Subtype.ext DirectSum.GSemiring.natCast_zero
  natCast_succ k := Subtype.ext (DirectSum.GSemiring.natCast_succ k)
  intCast z := ⟨DirectSum.GRing.intCast z, K.intCast_mem_zero z⟩
  intCast_ofNat k := Subtype.ext (DirectSum.GRing.intCast_ofNat k)
  intCast_negSucc_ofNat k := Subtype.ext (DirectSum.GRing.intCast_negSucc_ofNat k)

instance instReducedPowerOpsCarrier : ReducedPowerOps p K.Carrier where
  reducedPower k n :=
    { toFun := fun x ↦ ⟨reducedPower (p := p) k n x.1, K.reducedPower_mem k x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  bockstein n :=
    { toFun := fun x ↦ ⟨bockstein (p := p) n x.1, K.bockstein_mem x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }

private lemma val_eq_rec {u' v' : ℕ} (h : u' = v') (x : K.Carrier u') :
    (h ▸ x : K.Carrier v').1 = h ▸ x.1 := by
  subst h
  rfl

private lemma val_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → K.Carrier n) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum ({ toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl :
      K.Carrier n →+ A.carrier n }) f s

private lemma val_gCupPow (n : ℕ) (x : K.Carrier n) (r : ℕ) :
    (gCupPow n x r).1 = gCupPow n x.1 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [gCupPow_succ, gCupPow_succ, val_eq_rec]
    exact congrArg (cupPowDegree_eq n r ▸ DirectSum.gMulHom A.carrier · x.1) ih

private lemma val_gCartanTerm (m n k i : ℕ) (x : K.Carrier m) (y : K.Carrier n) :
    (gCartanTerm p m n k i x y).1 = gCartanTerm p m n k i x.1 y.1 := by
  by_cases hi : i ≤ k
  · rw [gCartanTerm_of_le p m n k i x y hi, gCartanTerm_of_le p m n k i x.1 y.1 hi, val_eq_rec]
    rfl
  · have hgt : k < i := Nat.lt_of_not_ge hi
    rw [gCartanTerm_of_gt p m n k i x y hgt, gCartanTerm_of_gt p m n k i x.1 y.1 hgt]
    rfl

instance instIsReducedPowerAlgebraCarrier : IsReducedPowerAlgebra p K.Carrier where
  reducedPower_zero n x := Subtype.ext <| by
    rw [val_eq_rec]
    exact IsReducedPowerAlgebra.reducedPower_zero (p := p) n x.1
  reducedPower_two_mul k x := Subtype.ext <| by
    rw [val_gCupPow]
    exact IsReducedPowerAlgebra.reducedPower_two_mul (p := p) k x.1
  reducedPower_eq_zero_of_lt n k x h := Subtype.ext <|
    IsReducedPowerAlgebra.reducedPower_eq_zero_of_lt (p := p) n k x.1 h
  reducedPower_mul m n k x y := Subtype.ext <| by
    change reducedPower (p := p) k (m + n) (DirectSum.gMulHom A.carrier x.1 y.1) =
      (∑ i ∈ Finset.range (k + 1), gCartanTerm p m n k i x y).1
    rw [val_sum]
    simp_rw [val_gCartanTerm]
    exact IsReducedPowerAlgebra.reducedPower_mul (p := p) m n k x.1 y.1
  bockstein_bockstein n x := Subtype.ext <|
    IsReducedPowerAlgebra.bockstein_bockstein (p := p) n x.1

instance instIsUnstableSteenrodAlgebraCarrier : IsUnstableSteenrodAlgebra p K.Carrier where
  gMul_comm m n x y := Subtype.ext <| by
    rw [gradedCastAddEquiv_apply, val_eq_rec]
    have hcomm := IsUnstableSteenrodAlgebra.gMul_comm (p := p) (A := A.carrier) m n x.1 y.1
    rwa [gradedCastAddEquiv_apply] at hcomm

/-- Induced object in `UnstableAlgebraCat p` of a sub-unstable-algebra `K`. -/
@[implicit_reducible]
def toObj : UnstableAlgebraCat.{u} p :=
  UnstableAlgebraCat.of p K.Carrier

@[simp, grind =]
lemma toObj_carrier : K.toObj.carrier = K.Carrier := rfl

/-- Canonical monomorphic inclusion `K.toObj ⟶ A` in `UnstableAlgebraCat p`. -/
def subtype : K.toObj ⟶ A where
  toLinearMap n := (K.submodule n).subtype
  map_one' := rfl
  map_mul' _ _ _ _ := rfl
  map_reducedPower' _ _ _ := rfl
  map_bockstein' _ _ := rfl

@[simp, grind =]
lemma subtype_toLinearMap (n : ℕ) :
    K.subtype.toLinearMap n = (K.submodule n).subtype := rfl

instance instMonoSubtype : Mono K.subtype :=
  UnstableAlgebraHom.mono_of_injective K.subtype fun _ ↦ Subtype.val_injective

end InducedObject

/-- Inclusion morphism `K₁.toObj ⟶ K₂.toObj` associated to `K₁ ≤ K₂`. -/
def inclusion {K₁ K₂ : SubUnstableAlgebra p A} (h : K₁ ≤ K₂) : K₁.toObj ⟶ K₂.toObj where
  toLinearMap n := Submodule.inclusion (h n)
  map_one' := rfl
  map_mul' _ _ _ _ := rfl
  map_reducedPower' _ _ _ := rfl
  map_bockstein' _ _ := rfl

@[reassoc (attr := simp)]
lemma inclusion_comp_subtype {K₁ K₂ : SubUnstableAlgebra p A} (h : K₁ ≤ K₂) :
    inclusion h ≫ K₂.subtype = K₁.subtype := by
  ext
  rfl

instance instMonoInclusion {K₁ K₂ : SubUnstableAlgebra p A} (h : K₁ ≤ K₂) :
    Mono (inclusion h) :=
  UnstableAlgebraHom.mono_of_injective (inclusion h) fun n ↦ Submodule.inclusion_injective (h n)

/-- Pullback of a sub-unstable-algebra along `f : A ⟶ B`. -/
def comap (f : A ⟶ B) (L : SubUnstableAlgebra p B) : SubUnstableAlgebra p A where
  submodule n := (L.submodule n).comap (f.toLinearMap n)
  one_mem' := by
    rw [Submodule.mem_comap, f.map_one]
    exact L.one_mem
  mul_mem' hx hy := by
    rw [Submodule.mem_comap, f.map_gMulHom]
    exact L.mul_mem hx hy
  reducedPower_mem' k {_ _} hx := by
    rw [Submodule.mem_comap, f.map_reducedPower]
    exact L.reducedPower_mem k hx
  bockstein_mem' hx := by
    rw [Submodule.mem_comap, f.map_bockstein]
    exact L.bockstein_mem hx

@[simp, grind =]
lemma comap_submodule (f : A ⟶ B) (L : SubUnstableAlgebra p B) (n : ℕ) :
    (comap f L).submodule n = (L.submodule n).comap (f.toLinearMap n) := rfl

/-- Pushforward (image) of a sub-unstable-algebra along `f : A ⟶ B`. -/
def map (f : A ⟶ B) (K : SubUnstableAlgebra p A) : SubUnstableAlgebra p B where
  submodule n := (K.submodule n).map (f.toLinearMap n)
  one_mem' := ⟨GradedMonoid.GOne.one, K.one_mem, f.map_one⟩
  mul_mem' := by
    rintro m n _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨DirectSum.gMulHom A.carrier x y, K.mul_mem hx hy, f.map_gMulHom m n x y⟩
  reducedPower_mem' := by
    rintro k n _ ⟨x, hx, rfl⟩
    exact ⟨reducedPower (p := p) k n x, K.reducedPower_mem k hx, f.map_reducedPower k n x⟩
  bockstein_mem' := by
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨bockstein (p := p) n x, K.bockstein_mem hx, f.map_bockstein n x⟩

@[simp, grind =]
lemma map_submodule (f : A ⟶ B) (K : SubUnstableAlgebra p A) (n : ℕ) :
    (map f K).submodule n = (K.submodule n).map (f.toLinearMap n) := rfl

/-- Galois connection between `SubUnstableAlgebra.map f` and `SubUnstableAlgebra.comap f`. -/
theorem gc_map_comap (f : A ⟶ B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ ⟨fun h n ↦ Submodule.map_le_iff_le_comap.mp (h n),
    fun h n ↦ Submodule.map_le_iff_le_comap.mpr (h n)⟩

end SubUnstableAlgebra

/-- Image sub-unstable-algebra of a morphism `f : A ⟶ B`. -/
def UnstableAlgebraHom.range {p : ℕ} {A B : UnstableAlgebraCat.{u} p} (f : A ⟶ B) :
    SubUnstableAlgebra p B :=
  SubUnstableAlgebra.map f ⊤

@[simp, grind =]
lemma UnstableAlgebraHom.range_submodule {p : ℕ} {A B : UnstableAlgebraCat.{u} p}
    (f : A ⟶ B) (n : ℕ) :
    f.range.submodule n = LinearMap.range (f.toLinearMap n) := by
  simp [UnstableAlgebraHom.range]

namespace SubUnstableAlgebra

variable {p : ℕ} {A B : UnstableAlgebraCat.{u} p}

/-- Factor a morphism `f : B ⟶ A` whose image lies in `K` through `K.toObj`. -/
def codRestrict (f : B ⟶ A) (K : SubUnstableAlgebra p A) (hf : f.range ≤ K) :
    B ⟶ K.toObj where
  toLinearMap n := (f.toLinearMap n).codRestrict (K.submodule n) fun x ↦
    hf n (by rw [UnstableAlgebraHom.range_submodule]; exact LinearMap.mem_range_self _ x)
  map_one' := Subtype.ext f.map_one
  map_mul' m n x y := Subtype.ext (f.map_gMulHom m n x y)
  map_reducedPower' k n x := Subtype.ext (f.map_reducedPower k n x)
  map_bockstein' n x := Subtype.ext (f.map_bockstein n x)

@[reassoc (attr := simp)]
lemma codRestrict_comp_subtype (f : B ⟶ A) (K : SubUnstableAlgebra p A) (hf : f.range ≤ K) :
    codRestrict f K hf ≫ K.subtype = f := by
  ext
  rfl

/-- Sub-unstable-algebra generated by a graded family of subsets `S : ∀ n, Set (A.carrier n)`. -/
def span (S : ∀ n : ℕ, Set (A.carrier n)) : SubUnstableAlgebra p A :=
  sInf {K : SubUnstableAlgebra p A | ∀ n, S n ⊆ K.submodule n}

lemma span_def (S : ∀ n : ℕ, Set (A.carrier n)) :
    span S = sInf {K : SubUnstableAlgebra p A | ∀ n, S n ⊆ K.submodule n} := rfl

theorem subset_span {S : ∀ n : ℕ, Set (A.carrier n)} (n : ℕ) :
    S n ⊆ (span S).submodule n := by
  intro x hx
  rw [span_def, sInf_submodule]
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  exact fun K hK ↦ hK n hx

@[simp, grind =]
theorem span_le {S : ∀ n : ℕ, Set (A.carrier n)} {K : SubUnstableAlgebra p A} :
    span S ≤ K ↔ ∀ n, S n ⊆ K.submodule n :=
  ⟨fun h n ↦ (subset_span n).trans (h n), fun h ↦ sInf_le h⟩

/-- Sub-unstable-algebra of `A` generated by the images of a family of morphisms `{f_i : B_i ⟶ A}`
(used for generalized Chern subrings and detection families). -/
def iSupRange {ι : Sort*} {B : ι → UnstableAlgebraCat.{u} p} (f : ∀ i, B i ⟶ A) :
    SubUnstableAlgebra p A :=
  ⨆ i, (f i).range

lemma iSupRange_def {ι : Sort*} {B : ι → UnstableAlgebraCat.{u} p} (f : ∀ i, B i ⟶ A) :
    iSupRange f = ⨆ i, (f i).range := rfl

theorem range_le_iSupRange {ι : Sort*} {B : ι → UnstableAlgebraCat.{u} p}
    (f : ∀ i, B i ⟶ A) (i : ι) :
    (f i).range ≤ iSupRange f :=
  le_iSup (fun j ↦ (f j).range) i

@[simp, grind =]
theorem iSupRange_le_iff {ι : Sort*} {B : ι → UnstableAlgebraCat.{u} p}
    {f : ∀ i, B i ⟶ A} {K : SubUnstableAlgebra p A} :
    iSupRange f ≤ K ↔ ∀ i, (f i).range ≤ K :=
  iSup_le_iff

end SubUnstableAlgebra

end SubUnstableAlgebras

/-! ### Part 2: Proper Sub-Unstable-Algebra Witness on Classifying Cohomology -/

section EvenSubUnstableAlgebra

/-- The even-degree sub-unstable-algebra $K_{\mathrm{ev}} \subseteq
H^\bullet(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$ supported in even degrees. -/
def evenSubUnstableAlgebra (p : ℕ) [Fact p.Prime] :
    SubUnstableAlgebra p (UnstableAlgebraCat.classifyingCohomology p) where
  submodule n := if n % 2 = 0 then ⊤ else ⊥
  one_mem' := Submodule.mem_top
  mul_mem' {m n x y} hx hy := by
    by_cases hm : m % 2 = 0
    · by_cases hn : n % 2 = 0
      · have hmn : (m + n) % 2 = 0 := by omega
        simp only [hmn, ↓reduceIte, Submodule.mem_top]
      · simp only [hn, ↓reduceIte, Submodule.mem_bot] at hy
        rw [hy, map_zero]
        exact Submodule.zero_mem _
    · simp only [hm, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero, AddMonoidHom.zero_apply]
      exact Submodule.zero_mem _
  reducedPower_mem' k {n x} hx := by
    by_cases hn : n % 2 = 0
    · have hnk : (n + 2 * k * (p - 1)) % 2 = 0 := by
        have : 2 * k * (p - 1) = 2 * (k * (p - 1)) := mul_assoc 2 k (p - 1)
        omega
      simp only [hnk, ↓reduceIte, Submodule.mem_top]
    · simp only [hn, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
  bockstein_mem' {n x} hx := by
    by_cases hn : n % 2 = 0
    · have h0 : bockstein (p := p) n x = 0 := by
        apply ClassifyingCohomology.ext
        rw [ClassifyingCohomology.toZMod_bockstein]
        have hn1 : n % 2 ≠ 1 := by omega
        simp [hn1]
      rw [h0]
      exact Submodule.zero_mem _
    · simp only [hn, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _

@[simp, grind =]
lemma evenSubUnstableAlgebra_submodule (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (evenSubUnstableAlgebra p).submodule n = if n % 2 = 0 then ⊤ else ⊥ := rfl

/-- Strict lower properness `⊥ < evenSubUnstableAlgebra p`. -/
theorem bot_lt_evenSubUnstableAlgebra (p : ℕ) [hp : Fact p.Prime] :
    ⊥ < evenSubUnstableAlgebra p := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
  let K₀ : SubUnstableAlgebra p (UnstableAlgebraCat.classifyingCohomology p) :=
    { submodule := fun n ↦ if n = 0 then ⊤ else ⊥
      one_mem' := Submodule.mem_top
      mul_mem' := fun {m n x y} hx hy ↦ by
        rcases m with _ | m <;> rcases n with _ | n
        · exact Submodule.mem_top
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Submodule.mem_bot] at hy
          rw [hy, map_zero]
          exact Submodule.zero_mem _
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, map_zero, AddMonoidHom.zero_apply]
          exact Submodule.zero_mem _
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, map_zero, AddMonoidHom.zero_apply]
          exact Submodule.zero_mem _
      reducedPower_mem' := fun k {n x} hx ↦ by
        rcases n with _ | n
        · rcases k with _ | k
          · have hdeg0 : 0 + 2 * 0 * (p - 1) = 0 := by omega
            simp only [hdeg0, ↓reduceIte, Submodule.mem_top]
          · rw [reducedPower_deg_zero_of_pos p (Nat.succ_pos k) x]
            exact Submodule.zero_mem _
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, map_zero]
          exact Submodule.zero_mem _
      bockstein_mem' := fun {n x} hx ↦ by
        rcases n with _ | n
        · have hmem0 : bockstein (p := p) 0 x ∈ (evenSubUnstableAlgebra p).submodule 1 :=
            (evenSubUnstableAlgebra p).bockstein_mem
              (by simp [evenSubUnstableAlgebra_submodule] :
                x ∈ (evenSubUnstableAlgebra p).submodule 0)
          simpa [evenSubUnstableAlgebra_submodule] using hmem0
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, map_zero]
          exact Submodule.zero_mem _ }
  have hle : evenSubUnstableAlgebra p ≤ K₀ := hbot ▸ bot_le
  have hmem : ClassifyingCohomology.ofZMod p 2 1 ∈ (evenSubUnstableAlgebra p).submodule 2 := by
    simp [evenSubUnstableAlgebra_submodule]
  have h0 : ClassifyingCohomology.ofZMod p 2 1 ∈ K₀.submodule 2 := hle 2 hmem
  simp only [K₀, (by decide : (2 : ℕ) ≠ 0), ↓reduceIte, Submodule.mem_bot] at h0
  have hz := congrArg (ClassifyingCohomology.toZMod p 2) h0
  simp at hz

/-- Strict upper properness `evenSubUnstableAlgebra p < ⊤`. -/
theorem evenSubUnstableAlgebra_lt_top (p : ℕ) [hp : Fact p.Prime] :
    evenSubUnstableAlgebra p < ⊤ := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have h1 : ClassifyingCohomology.ofZMod p 1 1 ∈
      (evenSubUnstableAlgebra p).submodule 1 := by
    rw [htop, SubUnstableAlgebra.top_submodule]
    exact Submodule.mem_top
  simp only [evenSubUnstableAlgebra_submodule, (by decide : 1 % 2 ≠ 0), ↓reduceIte,
    Submodule.mem_bot] at h1
  have hz := congrArg (ClassifyingCohomology.toZMod p 1) h1
  simp at hz

/-- Sharpness witness: `(evenSubUnstableAlgebra p).subtype` is not an isomorphism. -/
theorem not_isIso_subtype_evenSubUnstableAlgebra (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsIso (evenSubUnstableAlgebra p).subtype := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [UnstableAlgebraHom.isIso_iff_bijective]
  intro hbij
  obtain ⟨y, hxy⟩ := (hbij 1).2 (ClassifyingCohomology.ofZMod p 1 1)
  have hy0 : y = 0 := by
    apply Subtype.ext
    have hmem : y.1 ∈ (evenSubUnstableAlgebra p).submodule 1 := y.2
    simpa [evenSubUnstableAlgebra_submodule] using hmem
  rw [hy0, map_zero] at hxy
  have hz := congrArg (ClassifyingCohomology.toZMod p 1) hxy
  simp at hz

end EvenSubUnstableAlgebra

end AlgebraicTopology
