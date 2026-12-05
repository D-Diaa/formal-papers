module

public import PaperLib.Algebra.NonAssociative.Structurable
public import PaperLib.Algebra.NonAssociative.Structurable.MalcevOctonion

/-!
# Smirnov's 35-Dimensional Octonion Structurable Algebra $T(C)$

This module constructs Smirnov's $35$-dimensional exceptional structurable algebra
$T(C) = H \oplus S$ (Example $S6$ of Kaygorodov--Okhapkina) over an arbitrary commutative ring `R`
(with `2` invertible for the algebra product), building on `StructurableAlgebra.ImagOct R` from
`PaperLib.Algebra.NonAssociative.Structurable.MalcevOctonion`.

## Main declarations

- `StructurableAlgebra.SmirnovSym`, `StructurableAlgebra.symTensor`,
  `StructurableAlgebra.SmirnovSym.upperEquiv`, `StructurableAlgebra.SmirnovSym.finrank_smirnovSym`:
  the $28$-dimensional symmetric tensor square $H = S \otimes S / M$ represented as symmetric
  $7 \times 7$ matrices over `R`.
- `StructurableAlgebra.SmirnovAlgebra`, `StructurableAlgebra.SmirnovAlgebra.linearEquivProd`,
  `StructurableAlgebra.SmirnovAlgebra.ofH`, `StructurableAlgebra.SmirnovAlgebra.ofS`,
  `StructurableAlgebra.SmirnovAlgebra.finrank_smirnovAlgebra`: the $35$-dimensional carrier
  $H \oplus S$ and its canonical embeddings.
- `StructurableAlgebra.SmirnovAlgebra.odotHH`, `StructurableAlgebra.SmirnovAlgebra.odotSH`,
  `StructurableAlgebra.SmirnovAlgebra.bracketSH`, `StructurableAlgebra.SmirnovAlgebra.bracketHH`,
  `StructurableAlgebra.SmirnovAlgebra.odot`, `StructurableAlgebra.SmirnovAlgebra.bracket`,
  `StructurableAlgebra.SmirnovAlgebra.oneMatrix`: exact bilinear operations matching Smirnov
  (*Algebra and Logic* **29**(4) (1990), 331--336) and lines 205--221 of `1212.0618.tex` (with the
  typos on lines 206 and 208 corrected), coordinate formulas `bracketSH_malcevBasis_apply`,
  `bracketSH_malcevBasis_target_apply`, and `bracketSH_malcevBasis_target_zero_apply`.
- Algebraic instances on `SmirnovAlgebra R` (`[CommRing R] [Invertible (2 : R)]`): `NonAssocRing`,
  `StarRing`, `Module R`, `SMulCommClass R _ _`, `IsScalarTower R _ _`, `IsLinearStar R`,
  `Nontrivial`, `commutator_eq_bracket`, and concrete witnesses
  (`finrank_smirnovAlgebra_rat`, `not_commutative_smirnovAlgebra`,
  `not_associative_smirnovAlgebra`). Structurability (`IsStructurable R (SmirnovAlgebra R)`) is
  proved in `PaperLib.Algebra.NonAssociative.Structurable.SmirnovStructurable`.
-/

@[expose] public section

namespace StructurableAlgebra

open PaperLib.StructurableAlgebra

/-! ### 1. The 28-dimensional symmetric tensor square `SmirnovSym` -/

/-- The $28$-dimensional symmetric tensor square $H = S \otimes S / M$, modeled canonically as
symmetric $7 \times 7$ matrices over `R` representing $\sum_{i,j} M_{i,j} e_i \otimes e_j$. -/
@[ext]
structure SmirnovSym (R : Type*) where
  /-- Matrix entries `Fin 7 → Fin 7 → R`. -/
  val : Fin 7 → Fin 7 → R
  /-- Symmetry condition `val i j = val j i`. -/
  symm : ∀ i j : Fin 7, val i j = val j i

namespace SmirnovSym

variable {R : Type*}

/-- Zero symmetric $7 \times 7$ matrix. -/
instance [Zero R] : Zero (SmirnovSym R) := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩⟩

/-- Default element `0` of `SmirnovSym R`. -/
instance [Zero R] : Inhabited (SmirnovSym R) := ⟨0⟩

/-- Entrywise addition on `SmirnovSym R`. -/
instance [Add R] : Add (SmirnovSym R) :=
  ⟨fun M N ↦ ⟨fun i j ↦ M.val i j + N.val i j, fun i j ↦ by rw [M.symm, N.symm]⟩⟩

/-- Entrywise negation on `SmirnovSym R`. -/
instance [Neg R] : Neg (SmirnovSym R) :=
  ⟨fun M ↦ ⟨fun i j ↦ -M.val i j, fun i j ↦ by rw [M.symm]⟩⟩

/-- Entrywise subtraction on `SmirnovSym R`. -/
instance [Sub R] : Sub (SmirnovSym R) :=
  ⟨fun M N ↦ ⟨fun i j ↦ M.val i j - N.val i j, fun i j ↦ by rw [M.symm, N.symm]⟩⟩

/-- Entrywise scalar multiplication on `SmirnovSym R`. -/
instance {S : Type*} [SMul S R] : SMul S (SmirnovSym R) :=
  ⟨fun s M ↦ ⟨fun i j ↦ s • M.val i j, fun i j ↦ by rw [M.symm]⟩⟩

@[simp, grind =] theorem zero_val [Zero R] (i j : Fin 7) : (0 : SmirnovSym R).val i j = 0 := rfl

@[simp, grind =] theorem add_val [Add R] (M N : SmirnovSym R) (i j : Fin 7) :
    (M + N).val i j = M.val i j + N.val i j := rfl

@[simp, grind =] theorem neg_val [Neg R] (M : SmirnovSym R) (i j : Fin 7) :
    (-M).val i j = -M.val i j := rfl

@[simp, grind =] theorem sub_val [Sub R] (M N : SmirnovSym R) (i j : Fin 7) :
    (M - N).val i j = M.val i j - N.val i j := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S R] (s : S) (M : SmirnovSym R)
    (i j : Fin 7) : (s • M).val i j = s • M.val i j := rfl

/-- Additive commutative monoid structure on `SmirnovSym R`. -/
instance [AddCommMonoid R] : AddCommMonoid (SmirnovSym R) :=
  Function.Injective.addCommMonoid val (fun _ _ h ↦ SmirnovSym.ext h) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `SmirnovSym R`. -/
instance [AddCommGroup R] : AddCommGroup (SmirnovSym R) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ SmirnovSym.ext h) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `SmirnovSym R`. -/
instance [Semiring R] : Module R (SmirnovSym R) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ h ↦ SmirnovSym.ext h)
    (fun _ _ ↦ rfl)

/-- `SmirnovSym R` is nontrivial whenever `1 ≠ 0` in `R`. -/
instance [Zero R] [One R] [NeZero (1 : R)] : Nontrivial (SmirnovSym R) :=
  ⟨⟨0, ⟨fun _ _ ↦ 1, fun _ _ ↦ rfl⟩,
    fun h ↦ (NeZero.ne (1 : R)) (congrArg (fun M ↦ M.val 0 0) h).symm⟩⟩

/-- Canonical linear equivalence between `SmirnovSym R` and functions on upper-triangular pairs
`{p : Fin 7 × Fin 7 // p.1 ≤ p.2}`. -/
def upperEquiv (R : Type*) [Semiring R] :
    SmirnovSym R ≃ₗ[R] ({p : Fin 7 × Fin 7 // p.1 ≤ p.2} → R) where
  toFun M p := M.val p.1.1 p.1.2
  invFun f :=
    { val := fun i j ↦ if hij : i ≤ j then f ⟨(i, j), hij⟩ else f ⟨(j, i), le_of_not_ge hij⟩
      symm := fun i j ↦ by
        by_cases hij : i ≤ j
        · by_cases hji : j ≤ i
          · have heq : i = j := le_antisymm hij hji
            subst heq; simp
          · simp [hij, hji]
        · have hji : j ≤ i := le_of_not_ge hij
          simp [hij, hji] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    ext i j
    by_cases hij : i ≤ j
    · simp [hij]
    · simp [hij, M.symm i j]
  right_inv f := by ext p; simp [p.2]

private lemma card_upper_fin7 : Fintype.card {p : Fin 7 × Fin 7 // p.1 ≤ p.2} = 28 := by decide

/-- `SmirnovSym K` has dimension $28$ over any field `K`. -/
theorem finrank_smirnovSym (K : Type*) [Field K] : Module.finrank K (SmirnovSym K) = 28 := by
  rw [(upperEquiv K).finrank_eq, Module.finrank_fintype_fun_eq_card, card_upper_fin7]

end SmirnovSym

/-- Symmetric tensor product $u \otimes v \in H = S \otimes S / M$ represented as the symmetric
matrix with $(p, q)$-entry $\frac{1}{2}(u_p v_q + v_p u_q)$. -/
def symTensor {R : Type*} [CommRing R] [Invertible (2 : R)] (u v : ImagOct R) : SmirnovSym R where
  val p q := ⅟(2 : R) * (u.toFun p * v.toFun q + v.toFun p * u.toFun q)
  symm p q := by ring

/-- Definitional unfolding of `symTensor`. -/
theorem symTensor_def {R : Type*} [CommRing R] [Invertible (2 : R)] (u v : ImagOct R) :
    symTensor u v =
      ⟨fun p q ↦ ⅟(2 : R) * (u.toFun p * v.toFun q + v.toFun p * u.toFun q),
        fun _ _ ↦ by ring⟩ := rfl

@[simp, grind =] theorem symTensor_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u v : ImagOct R) (p q : Fin 7) :
    (symTensor u v).val p q = ⅟(2 : R) * (u.toFun p * v.toFun q + v.toFun p * u.toFun q) := rfl

section SymTensorProps

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Symmetry of the symmetric tensor product `symTensor`. -/
theorem symTensor_comm (u v : ImagOct R) : symTensor u v = symTensor v u := by
  ext p q; simp [add_comm]

@[simp] theorem symTensor_zero_left (v : ImagOct R) : symTensor (0 : ImagOct R) v = 0 := by
  ext p q; simp

@[simp] theorem symTensor_zero_right (u : ImagOct R) : symTensor u (0 : ImagOct R) = 0 := by
  ext p q; simp

/-- Left additivity of `symTensor`. -/
theorem symTensor_add_left (u₁ u₂ v : ImagOct R) :
    symTensor (u₁ + u₂) v = symTensor u₁ v + symTensor u₂ v := by
  ext p q; simp; ring

/-- Right additivity of `symTensor`. -/
theorem symTensor_add_right (u v₁ v₂ : ImagOct R) :
    symTensor u (v₁ + v₂) = symTensor u v₁ + symTensor u v₂ := by
  ext p q; simp; ring

@[simp, grind =] theorem symTensor_smul_left (r : R) (u v : ImagOct R) :
    symTensor (r • u) v = r • symTensor u v := by
  ext p q; simp; ring

@[simp, grind =] theorem symTensor_smul_right (r : R) (u v : ImagOct R) :
    symTensor u (r • v) = r • symTensor u v := by
  ext p q; simp; ring

end SymTensorProps

/-! ### 2. Smirnov's 35-dimensional algebra `SmirnovAlgebra` -/

/-- Smirnov's $35$-dimensional exceptional structurable algebra $T(C) = H \oplus S$ over `R`,
carrying symmetric component `h : SmirnovSym R` ($28$-dimensional) and skew component
`s : ImagOct R` ($7$-dimensional). -/
@[ext]
structure SmirnovAlgebra (R : Type*) where
  /-- Hermitian component in $H = S \otimes S / M$. -/
  h : SmirnovSym R
  /-- Skew-hermitian Malcev component in $S$. -/
  s : ImagOct R

namespace SmirnovAlgebra

section Additive

variable {R : Type*}

/-- Zero element of `SmirnovAlgebra R`. -/
instance [Zero R] : Zero (SmirnovAlgebra R) := ⟨⟨0, 0⟩⟩

/-- Default element `0` of `SmirnovAlgebra R`. -/
instance [Zero R] : Inhabited (SmirnovAlgebra R) := ⟨0⟩

/-- Componentwise addition on `SmirnovAlgebra R`. -/
instance [Add R] : Add (SmirnovAlgebra R) := ⟨fun x y ↦ ⟨x.h + y.h, x.s + y.s⟩⟩

/-- Componentwise negation on `SmirnovAlgebra R`. -/
instance [Neg R] : Neg (SmirnovAlgebra R) := ⟨fun x ↦ ⟨-x.h, -x.s⟩⟩

/-- Componentwise subtraction on `SmirnovAlgebra R`. -/
instance [Sub R] : Sub (SmirnovAlgebra R) := ⟨fun x y ↦ ⟨x.h - y.h, x.s - y.s⟩⟩

/-- Componentwise scalar multiplication on `SmirnovAlgebra R`. -/
instance {S : Type*} [SMul S R] : SMul S (SmirnovAlgebra R) := ⟨fun c x ↦ ⟨c • x.h, c • x.s⟩⟩

@[simp, grind =] theorem zero_h [Zero R] : (0 : SmirnovAlgebra R).h = 0 := rfl

@[simp, grind =] theorem zero_s [Zero R] : (0 : SmirnovAlgebra R).s = 0 := rfl

@[simp, grind =] theorem add_h [Add R] (x y : SmirnovAlgebra R) : (x + y).h = x.h + y.h := rfl

@[simp, grind =] theorem add_s [Add R] (x y : SmirnovAlgebra R) : (x + y).s = x.s + y.s := rfl

@[simp, grind =] theorem neg_h [Neg R] (x : SmirnovAlgebra R) : (-x).h = -x.h := rfl

@[simp, grind =] theorem neg_s [Neg R] (x : SmirnovAlgebra R) : (-x).s = -x.s := rfl

@[simp, grind =] theorem sub_h [Sub R] (x y : SmirnovAlgebra R) : (x - y).h = x.h - y.h := rfl

@[simp, grind =] theorem sub_s [Sub R] (x y : SmirnovAlgebra R) : (x - y).s = x.s - y.s := rfl

@[simp, grind =] theorem smul_h {S : Type*} [SMul S R] (c : S) (x : SmirnovAlgebra R) :
    (c • x).h = c • x.h := rfl

@[simp, grind =] theorem smul_s {S : Type*} [SMul S R] (c : S) (x : SmirnovAlgebra R) :
    (c • x).s = c • x.s := rfl

/-- Additive commutative monoid structure on `SmirnovAlgebra R`. -/
instance [AddCommMonoid R] : AddCommMonoid (SmirnovAlgebra R) :=
  Function.Injective.addCommMonoid (fun x : SmirnovAlgebra R ↦ (x.h, x.s))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `SmirnovAlgebra R`. -/
instance [AddCommGroup R] : AddCommGroup (SmirnovAlgebra R) :=
  Function.Injective.addCommGroup (fun x : SmirnovAlgebra R ↦ (x.h, x.s))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `SmirnovAlgebra R`. -/
instance [Semiring R] : Module R (SmirnovAlgebra R) :=
  Function.Injective.module R
    ⟨⟨fun x : SmirnovAlgebra R ↦ (x.h, x.s), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) (fun _ _ ↦ rfl)

/-- Canonical linear equivalence `SmirnovAlgebra R ≃ₗ[R] SmirnovSym R × ImagOct R`. -/
def linearEquivProd (R : Type*) [Semiring R] :
    SmirnovAlgebra R ≃ₗ[R] SmirnovSym R × ImagOct R where
  toFun x := (x.h, x.s)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem linearEquivProd_apply [Semiring R] (x : SmirnovAlgebra R) :
    linearEquivProd R x = (x.h, x.s) := rfl

@[simp, grind =] theorem linearEquivProd_symm_apply [Semiring R]
    (p : SmirnovSym R × ImagOct R) : (linearEquivProd R).symm p = ⟨p.1, p.2⟩ := rfl

/-- `SmirnovAlgebra K` has dimension $35 = 28 + 7$ over any field `K`. -/
theorem finrank_smirnovAlgebra (K : Type*) [Field K] :
    Module.finrank K (SmirnovAlgebra K) = 35 := by
  have : Module.Finite K (SmirnovSym K) := Module.Finite.equiv (SmirnovSym.upperEquiv K).symm
  have : Module.Finite K (ImagOct K) := Module.Finite.equiv (ImagOct.linearEquiv K).symm
  rw [(linearEquivProd K).finrank_eq, Module.finrank_prod, SmirnovSym.finrank_smirnovSym,
    ImagOct.finrank_imagOct]

/-- Canonical `R`-linear embedding $h \mapsto (h, 0)$ of $H = \mathrm{SmirnovSym}\,R$ into
`SmirnovAlgebra R`. -/
def ofH {R : Type*} [Semiring R] : SmirnovSym R →ₗ[R] SmirnovAlgebra R where
  toFun h := ⟨h, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem ofH_h [Semiring R] (h : SmirnovSym R) : (ofH h).h = h := rfl

@[simp, grind =] theorem ofH_s [Semiring R] (h : SmirnovSym R) : (ofH h).s = 0 := rfl

/-- Canonical `R`-linear embedding $s \mapsto (0, s)$ of $S = \mathrm{ImagOct}\,R$ into
`SmirnovAlgebra R`. -/
def ofS {R : Type*} [Semiring R] : ImagOct R →ₗ[R] SmirnovAlgebra R where
  toFun s := ⟨0, s⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem ofS_h [Semiring R] (s : ImagOct R) : (ofS s).h = 0 := rfl

@[simp, grind =] theorem ofS_s [Semiring R] (s : ImagOct R) : (ofS s).s = s := rfl

/-- Decomposition `ofH x.h + ofS x.s = x` in `SmirnovAlgebra R`. -/
theorem ofH_add_ofS [Semiring R] (x : SmirnovAlgebra R) : ofH x.h + ofS x.s = x := by
  ext <;> simp

end Additive

/-! ### 3. Bilinear symmetric and skew operations on `H ⊕ S` -/

section Operations

variable {R : Type*} [CommRing R]

/-- Commutative $H \times H \to H$ operation $(s_1 \otimes s_2) \odot (s_3 \otimes s_4)$
on symmetric matrices:
$(M \odot N)_{p,q} = 2\sum_{i,j,k,l} M_{ij} N_{kl} \gamma(i,k,p)\gamma(j,l,q)
- 2(\mathrm{tr}\,M) N_{pq} - 2(\mathrm{tr}\,N) M_{pq}$. -/
def odotHH (M N : SmirnovSym R) : SmirnovSym R where
  val p q :=
    (2 : R) * (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) -
    (2 : R) * (∑ i : Fin 7, M.val i i) * N.val p q -
    (2 : R) * (∑ i : Fin 7, N.val i i) * M.val p q
  symm p q := by
    have hsum :
        (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
          M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) =
        (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
          M.val i j * N.val k l * (octStruct i k q : R) * (octStruct j l p : R)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        (∑ i : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
            M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R))
          = ∑ i : Fin 7, ∑ l : Fin 7, ∑ k : Fin 7,
              M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin 7, ∑ l : Fin 7, ∑ k : Fin 7,
              M.val j i * N.val l k * (octStruct j l q : R) * (octStruct i k p : R) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            rw [M.symm i j, N.symm k l]; ring
    rw [hsum, M.symm p q, N.symm p q]

@[simp, grind =] theorem odotHH_apply (M N : SmirnovSym R) (p q : Fin 7) :
    (odotHH M N).val p q =
      (2 : R) * (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) -
      (2 : R) * (∑ i : Fin 7, M.val i i) * N.val p q -
      (2 : R) * (∑ i : Fin 7, N.val i i) * M.val p q := rfl

/-- Commutativity of `odotHH`. -/
theorem odotHH_comm (M N : SmirnovSym R) : odotHH M N = odotHH N M := by
  ext p q
  simp only [odotHH_apply]
  have hsum :
      (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) =
      (∑ k : Fin 7, ∑ l : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
        N.val k l * M.val i j * (octStruct k i p : R) * (octStruct l j q : R)) := by
    calc
      _ = ∑ i : Fin 7, ∑ k : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7,
            M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7,
            M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R) :=
          Finset.sum_comm
      _ = ∑ k : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7, ∑ j : Fin 7,
            M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 7, ∑ l : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
            M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [octStruct_swap i k p, octStruct_swap j l q, Int.cast_neg, Int.cast_neg]; ring
  rw [hsum]; ring

/-- Commutative $S \times H \to S$ action
$(s \odot M)_r = -2 (\mathrm{tr}\,M) s_r - 2 \sum_i M_{r i} s_i$. -/
def odotSH (s : ImagOct R) (M : SmirnovSym R) : ImagOct R :=
  ⟨fun r ↦ -(2 : R) * (∑ i : Fin 7, M.val i i) * s.toFun r -
    (2 : R) * ∑ i : Fin 7, M.val r i * s.toFun i⟩

@[simp, grind =] theorem odotSH_apply (s : ImagOct R) (M : SmirnovSym R) (r : Fin 7) :
    (odotSH s M).toFun r =
      -(2 : R) * (∑ i : Fin 7, M.val i i) * s.toFun r -
        (2 : R) * ∑ i : Fin 7, M.val r i * s.toFun i := rfl

/-- Anticommutative bracket $[s, M] \in H$ for $s \in S$ and $M \in H$:
$[s, M]_{p, q} = \sum_{k, i} 2 (\gamma(k, i, p) M_{i, q} + \gamma(k, i, q) M_{i, p}) s_k$. -/
def bracketSH (s : ImagOct R) (M : SmirnovSym R) : SmirnovSym R where
  val p q := ∑ k : Fin 7, ∑ i : Fin 7,
    ((2 : R) * (octStruct k i p : R) * M.val i q +
     (2 : R) * (octStruct k i q : R) * M.val i p) * s.toFun k
  symm p q := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem bracketSH_apply (s : ImagOct R) (M : SmirnovSym R) (p q : Fin 7) :
    (bracketSH s M).val p q = ∑ k : Fin 7, ∑ i : Fin 7,
      ((2 : R) * (octStruct k i p : R) * M.val i q +
       (2 : R) * (octStruct k i q : R) * M.val i p) * s.toFun k := rfl

/-- Anticommutative bracket $[M, N] \in S$ for $M, N \in H$:
$[M, N]_r = -8 \sum_{i, j, l} M_{j, i} N_{i, l} \gamma(j, l, r)$. -/
def bracketHH (M N : SmirnovSym R) : ImagOct R :=
  ⟨fun r ↦ ∑ j : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7,
    -(8 : R) * M.val j i * N.val i l * (octStruct j l r : R)⟩

@[simp, grind =] theorem bracketHH_apply (M N : SmirnovSym R) (r : Fin 7) :
    (bracketHH M N).toFun r = ∑ j : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7,
      -(8 : R) * M.val j i * N.val i l * (octStruct j l r : R) := rfl

/-- Anticommutativity of `bracketHH`. -/
theorem bracketHH_swap (M N : SmirnovSym R) : bracketHH M N = -bracketHH N M := by
  ext r; simp only [bracketHH_apply, ImagOct.neg_toFun]
  calc
    _ = ∑ j : Fin 7, ∑ l : Fin 7, ∑ i : Fin 7,
          -(8 : R) * M.val j i * N.val i l * (octStruct j l r : R) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l : Fin 7, ∑ j : Fin 7, ∑ i : Fin 7,
          -(8 : R) * M.val j i * N.val i l * (octStruct j l r : R) := Finset.sum_comm
    _ = ∑ l : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
          -(8 : R) * M.val j i * N.val i l * (octStruct j l r : R) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [M.symm j i, N.symm i l, octStruct_swap l j r, Int.cast_neg]; ring

private lemma odotHH_zero_left (N : SmirnovSym R) : odotHH (0 : SmirnovSym R) N = 0 := by
  ext p q; simp

private lemma odotHH_add_left (M₁ M₂ N : SmirnovSym R) :
    odotHH (M₁ + M₂) N = odotHH M₁ N + odotHH M₂ N := by
  ext p q; simp only [odotHH_apply, SmirnovSym.add_val]
  have h1 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      (M₁.val i j + M₂.val i j) * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) =
      (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        M₁.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) +
      (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        M₂.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, Finset.sum_add_distrib]; ring

private lemma odotHH_smul_left (c : R) (M N : SmirnovSym R) :
    odotHH (c • M) N = c • odotHH M N := by
  ext p q; simp only [odotHH_apply, SmirnovSym.smul_val, smul_eq_mul]
  have h1 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      (c * M.val i j) * N.val k l * (octStruct i k p : R) * (octStruct j l q : R)) =
      c * ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        M.val i j * N.val k l * (octStruct i k p : R) * (octStruct j l q : R) := by
    simp only [mul_assoc, ← Finset.mul_sum]
  rw [h1, ← Finset.mul_sum]; ring

private lemma odotSH_zero_left (M : SmirnovSym R) : odotSH (0 : ImagOct R) M = 0 := by ext r; simp

private lemma odotSH_zero_right (s : ImagOct R) : odotSH s (0 : SmirnovSym R) = 0 := by ext r; simp

private lemma odotSH_add_left (s₁ s₂ : ImagOct R) (M : SmirnovSym R) :
    odotSH (s₁ + s₂) M = odotSH s₁ M + odotSH s₂ M := by
  ext r; simp only [odotSH_apply, ImagOct.add_toFun, mul_add, Finset.sum_add_distrib]; ring

private lemma odotSH_add_right (s : ImagOct R) (M₁ M₂ : SmirnovSym R) :
    odotSH s (M₁ + M₂) = odotSH s M₁ + odotSH s M₂ := by
  ext r
  simp only [odotSH_apply, SmirnovSym.add_val, ImagOct.add_toFun, add_mul, Finset.sum_add_distrib]
  ring

private lemma odotSH_smul_left (c : R) (s : ImagOct R) (M : SmirnovSym R) :
    odotSH (c • s) M = c • odotSH s M := by
  ext r; simp only [odotSH_apply, ImagOct.smul_toFun, smul_eq_mul]
  rw [show (∑ i : Fin 7, M.val r i * (c * s.toFun i)) = c * ∑ i : Fin 7, M.val r i * s.toFun i from
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma odotSH_smul_right (c : R) (s : ImagOct R) (M : SmirnovSym R) :
    odotSH s (c • M) = c • odotSH s M := by
  ext r; simp only [odotSH_apply, SmirnovSym.smul_val, ImagOct.smul_toFun, smul_eq_mul]
  rw [← Finset.mul_sum, show (∑ i : Fin 7, c * M.val r i * s.toFun i) =
    c * ∑ i : Fin 7, M.val r i * s.toFun i from
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma bracketSH_zero_left (M : SmirnovSym R) : bracketSH (0 : ImagOct R) M = 0 := by
  ext p q; simp

private lemma bracketSH_zero_right (s : ImagOct R) : bracketSH s (0 : SmirnovSym R) = 0 := by
  ext p q; simp

private lemma bracketSH_add_left (s₁ s₂ : ImagOct R) (M : SmirnovSym R) :
    bracketSH (s₁ + s₂) M = bracketSH s₁ M + bracketSH s₂ M := by
  ext p q
  simp only [bracketSH_apply, ImagOct.add_toFun, SmirnovSym.add_val, mul_add,
    Finset.sum_add_distrib]

private lemma bracketSH_add_right (s : ImagOct R) (M₁ M₂ : SmirnovSym R) :
    bracketSH s (M₁ + M₂) = bracketSH s M₁ + bracketSH s M₂ := by
  ext p q; simp only [bracketSH_apply, SmirnovSym.add_val, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketSH_smul_left (c : R) (s : ImagOct R) (M : SmirnovSym R) :
    bracketSH (c • s) M = c • bracketSH s M := by
  ext p q; simp only [bracketSH_apply, ImagOct.smul_toFun, SmirnovSym.smul_val, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketSH_smul_right (c : R) (s : ImagOct R) (M : SmirnovSym R) :
    bracketSH s (c • M) = c • bracketSH s M := by
  ext p q; simp only [bracketSH_apply, SmirnovSym.smul_val, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketHH_zero_left (N : SmirnovSym R) : bracketHH (0 : SmirnovSym R) N = 0 := by
  ext r; simp

private lemma bracketHH_zero_right (M : SmirnovSym R) : bracketHH M (0 : SmirnovSym R) = 0 := by
  ext r; simp

private lemma bracketHH_add_left (M₁ M₂ N : SmirnovSym R) :
    bracketHH (M₁ + M₂) N = bracketHH M₁ N + bracketHH M₂ N := by
  ext r; simp only [bracketHH_apply, SmirnovSym.add_val, ImagOct.add_toFun,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketHH_add_right (M N₁ N₂ : SmirnovSym R) :
    bracketHH M (N₁ + N₂) = bracketHH M N₁ + bracketHH M N₂ := by
  ext r; simp only [bracketHH_apply, SmirnovSym.add_val, ImagOct.add_toFun,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketHH_smul_left (c : R) (M N : SmirnovSym R) :
    bracketHH (c • M) N = c • bracketHH M N := by
  ext r; simp only [bracketHH_apply, SmirnovSym.smul_val, ImagOct.smul_toFun, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketHH_smul_right (c : R) (M N : SmirnovSym R) :
    bracketHH M (c • N) = c • bracketHH M N := by
  ext r; simp only [bracketHH_apply, SmirnovSym.smul_val, ImagOct.smul_toFun, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate formula for `[e_k, M]_{p,q}` on any symmetric matrix `M : SmirnovSym R`:
$[e_k, M]_{p, q} = \sum_i (2\gamma(k, i, p) M_{i, q} + 2\gamma(k, i, q) M_{i, p})$. -/
theorem bracketSH_malcevBasis_apply (M : SmirnovSym R) (k p q : Fin 7) :
    (bracketSH (ImagOct.basisVec k) M).val p q =
      ∑ i : Fin 7, ((2 : R) * (octStruct k i p : R) * M.val i q +
        (2 : R) * (octStruct k i q : R) * M.val i p) := by
  rw [bracketSH_apply, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · intro r _ hrk; simp [hrk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- For distinct `i, j : Fin 7`, the `(i, octTarget i j)` entry of `[e_i, M]` is
`2 * octSign i j * M.val i j`. -/
theorem bracketSH_malcevBasis_target_apply (M : SmirnovSym R) {i j : Fin 7} (hij : i ≠ j) :
    (bracketSH (ImagOct.basisVec i) M).val i (octTarget i j) =
      (2 : R) * (octSign i j : R) * M.val i j := by
  rw [bracketSH_malcevBasis_apply]
  simp_rw [octStruct_self_right i, Int.cast_zero, mul_zero, zero_mul, zero_add]
  rw [Finset.sum_eq_single j]
  · rw [octStruct_target_left hij]; simp [M.symm j i]
  · intro r _ hrj; rw [octStruct_target_left hij]; simp [hrj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- For nonzero `i : Fin 7`, the `(0, i)` entry of `[e_{octTarget 0 i}, M]` is
`2 * octSign 0 i * (M.val 0 0 - M.val i i)`. -/
theorem bracketSH_malcevBasis_target_zero_apply (M : SmirnovSym R) {i : Fin 7} (hi : i ≠ 0) :
    (bracketSH (ImagOct.basisVec (octTarget 0 i)) M).val 0 i =
      (2 : R) * (octSign 0 i : R) * (M.val 0 0 - M.val i i) := by
  rw [bracketSH_malcevBasis_apply]
  have h1 : (∑ r : Fin 7, (2 : R) * (octStruct (octTarget 0 i) r 0 : R) * M.val r i) =
      -(2 : R) * (octSign 0 i : R) * M.val i i := by
    rw [Finset.sum_eq_single i]
    · rw [octStruct_target_zero_left hi]; simp
    · intro r _ hri; rw [octStruct_target_zero_left hi]; simp [hri]
    · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
  have h2 : (∑ r : Fin 7, (2 : R) * (octStruct (octTarget 0 i) r i : R) * M.val r 0) =
      (2 : R) * (octSign 0 i : R) * M.val 0 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [octStruct_target_zero_right hi]; simp
    · intro r _ hr0; rw [octStruct_target_zero_right hi]; simp [hr0]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  rw [Finset.sum_add_distrib, h1, h2]; ring

/-- Anticommutative bracket $[x, y]$ on `SmirnovAlgebra R`. -/
def bracket (x y : SmirnovAlgebra R) : SmirnovAlgebra R :=
  ⟨bracketSH x.s y.h - bracketSH y.s x.h, bracketHH x.h y.h + malcevBracket x.s y.s⟩

/-- Definitional unfolding of `bracket`. -/
theorem bracket_def (x y : SmirnovAlgebra R) :
    bracket x y = ⟨bracketSH x.s y.h - bracketSH y.s x.h,
      bracketHH x.h y.h + malcevBracket x.s y.s⟩ := rfl

@[simp, grind =] theorem bracket_h (x y : SmirnovAlgebra R) :
    (bracket x y).h = bracketSH x.s y.h - bracketSH y.s x.h := rfl

@[simp, grind =] theorem bracket_s (x y : SmirnovAlgebra R) :
    (bracket x y).s = bracketHH x.h y.h + malcevBracket x.s y.s := rfl

/-- Antisymmetry of `bracket`. -/
theorem bracket_swap (x y : SmirnovAlgebra R) : bracket y x = -bracket x y := by
  ext
  · simp [sub_eq_add_neg, add_comm]
  · simp only [bracket_s, neg_s, ImagOct.neg_toFun, ImagOct.add_toFun]
    rw [bracketHH_swap y.h x.h, malcevBracket_swap y.s x.s]
    simp; ring

@[simp] theorem bracket_zero_left (y : SmirnovAlgebra R) : bracket 0 y = 0 := by
  ext <;> simp [bracketSH_zero_left, bracketSH_zero_right, bracketHH_zero_left]

@[simp] theorem bracket_zero_right (x : SmirnovAlgebra R) : bracket x 0 = 0 := by
  have h := bracket_swap (0 : SmirnovAlgebra R) x; rwa [bracket_zero_left, neg_zero] at h

private lemma bracket_add_left (x₁ x₂ y : SmirnovAlgebra R) :
    bracket (x₁ + x₂) y = bracket x₁ y + bracket x₂ y := by
  ext <;> simp [bracketSH_add_left, bracketSH_add_right, bracketHH_add_left,
    malcevBracket_add_left] <;> abel

private lemma bracket_add_right (x y₁ y₂ : SmirnovAlgebra R) :
    bracket x (y₁ + y₂) = bracket x y₁ + bracket x y₂ := by
  ext <;> simp [bracketSH_add_left, bracketSH_add_right, bracketHH_add_right,
    malcevBracket_add_right] <;> abel

private lemma bracket_smul_left (c : R) (x y : SmirnovAlgebra R) :
    bracket (c • x) y = c • bracket x y := by
  ext
  · simp [bracketSH_smul_left, bracketSH_smul_right]; ring
  · simp [bracketHH_smul_left]

private lemma bracket_smul_right (c : R) (x y : SmirnovAlgebra R) :
    bracket x (c • y) = c • bracket x y := by
  ext
  · simp [bracketSH_smul_left, bracketSH_smul_right]; ring
  · simp [bracketHH_smul_right]

private lemma bracketSH_neg_left (s : ImagOct R) (M : SmirnovSym R) :
    bracketSH (-s) M = -bracketSH s M := by
  have h := bracketSH_smul_left (-1 : R) s M; rwa [neg_one_smul, neg_one_smul] at h

private lemma odotSH_neg_left (s : ImagOct R) (M : SmirnovSym R) :
    odotSH (-s) M = -odotSH s M := by
  have h := odotSH_smul_left (-1 : R) s M; rwa [neg_one_smul, neg_one_smul] at h

private lemma odotHH_oneMatrix_quad (M : SmirnovSym R) (p q : Fin 7) :
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
      M.val i j * ((octStruct i k p : R) * (octStruct j k q : R) +
        (octStruct j k p : R) * (octStruct i k q : R))) =
      2 * ((∑ i : Fin 7, M.val i i) * (if p = q then 1 else 0) - M.val p q) := by
  have hmagic (i j : Fin 7) :
      (∑ k : Fin 7, ((octStruct i k p : R) * (octStruct j k q : R) +
        (octStruct j k p : R) * (octStruct i k q : R))) =
      (2 : R) * (if i = j then 1 else 0) * (if p = q then 1 else 0) -
        ((if i = p ∧ j = q then 1 else 0) + (if j = p ∧ i = q then 1 else 0)) := by
    have hcast := congrArg (Int.cast : ℤ → R) (octStruct_contract_symm i j p q)
    push_cast at hcast; exact hcast
  simp_rw [← Finset.mul_sum, hmagic, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have ht1 : (∑ i : Fin 7, ∑ j : Fin 7,
      M.val i j * ((2 : R) * (if i = j then 1 else 0) * (if p = q then 1 else 0))) =
      (2 : R) * (∑ i : Fin 7, M.val i i) * (if p = q then 1 else 0) := by
    have hi (i : Fin 7) : (∑ j : Fin 7,
        M.val i j * ((2 : R) * (if i = j then 1 else 0) * (if p = q then 1 else 0))) =
        M.val i i * ((2 : R) * (if p = q then 1 else 0)) := by simp
    simp_rw [hi, ← Finset.sum_mul]; ring
  have ht2 : (∑ i : Fin 7, ∑ j : Fin 7,
      M.val i j * (if i = p ∧ j = q then 1 else 0)) = M.val p q := by
    rw [Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
      (fun h ↦ False.elim (h (Finset.mem_univ p)))]; simp
  have ht3 : (∑ i : Fin 7, ∑ j : Fin 7,
      M.val i j * (if j = p ∧ i = q then 1 else 0)) = M.val q p := by
    rw [Finset.sum_eq_single q (fun i _ hiq ↦ by simp [hiq])
      (fun h ↦ False.elim (h (Finset.mem_univ q)))]; simp
  rw [ht1, ht2, ht3, M.symm q p]; ring

/-- Involution $\overline{h + s} = h - s$ on `SmirnovAlgebra R`. -/
instance instStar : Star (SmirnovAlgebra R) := ⟨fun x ↦ ⟨x.h, -x.s⟩⟩

@[simp, grind =] theorem star_h (x : SmirnovAlgebra R) : (star x).h = x.h := rfl

@[simp, grind =] theorem star_s (x : SmirnovAlgebra R) : (star x).s = -x.s := rfl

/-- The involution `star` on `SmirnovAlgebra R` is `R`-linear. -/
instance instIsLinearStar : IsLinearStar R (SmirnovAlgebra R) :=
  ⟨fun c x ↦ by ext <;> simp⟩

/-! ### 4. Algebra product, unit, involution, and ring instances -/

section InvertibleTwo

variable [Invertible (2 : R)]

/-- Commutative operation $x \odot y$ on `SmirnovAlgebra R`. -/
def odot (x y : SmirnovAlgebra R) : SmirnovAlgebra R :=
  ⟨odotHH x.h y.h + symTensor x.s y.s, odotSH x.s y.h + odotSH y.s x.h⟩

/-- Definitional unfolding of `odot`. -/
theorem odot_def (x y : SmirnovAlgebra R) :
    odot x y = ⟨odotHH x.h y.h + symTensor x.s y.s, odotSH x.s y.h + odotSH y.s x.h⟩ := rfl

@[simp, grind =] theorem odot_h (x y : SmirnovAlgebra R) :
    (odot x y).h = odotHH x.h y.h + symTensor x.s y.s := rfl

@[simp, grind =] theorem odot_s (x y : SmirnovAlgebra R) :
    (odot x y).s = odotSH x.s y.h + odotSH y.s x.h := rfl

/-- Commutativity of `odot`. -/
theorem odot_comm (x y : SmirnovAlgebra R) : odot x y = odot y x := by
  ext <;> simp [odotHH_comm, symTensor_comm, add_comm]

/-- Self-vanishing `[x, x] = 0` of `bracket`. -/
@[simp, grind =] theorem bracket_self (x : SmirnovAlgebra R) : bracket x x = 0 := by
  have h : bracketHH x.h x.h = 0 := by
    have h2 : (2 : R) • bracketHH x.h x.h = 0 := by
      calc
        (2 : R) • bracketHH x.h x.h = bracketHH x.h x.h + bracketHH x.h x.h := two_smul R _
        _ = bracketHH x.h x.h + -bracketHH x.h x.h :=
          congrArg (bracketHH x.h x.h + ·) (bracketHH_swap x.h x.h)
        _ = 0 := add_neg_cancel _
    simpa [smul_smul, invOf_mul_self] using congrArg (⅟(2 : R) • ·) h2
  ext <;> simp [h]

@[simp] theorem odot_zero_left (y : SmirnovAlgebra R) : odot 0 y = 0 := by
  ext <;> simp [odotHH_zero_left, odotSH_zero_left, odotSH_zero_right]

@[simp] theorem odot_zero_right (x : SmirnovAlgebra R) : odot x 0 = 0 := by
  rw [odot_comm, odot_zero_left]

private lemma odot_add_left (x₁ x₂ y : SmirnovAlgebra R) :
    odot (x₁ + x₂) y = odot x₁ y + odot x₂ y := by
  ext <;> simp [odotHH_add_left, symTensor_add_left, odotSH_add_left, odotSH_add_right] <;> abel

private lemma odot_add_right (x y₁ y₂ : SmirnovAlgebra R) :
    odot x (y₁ + y₂) = odot x y₁ + odot x y₂ := by
  rw [odot_comm, odot_add_left, odot_comm y₁ x, odot_comm y₂ x]

private lemma odot_smul_left (c : R) (x y : SmirnovAlgebra R) : odot (c • x) y = c • odot x y := by
  ext <;> simp [odotHH_smul_left, odotSH_smul_left, odotSH_smul_right]

private lemma odot_smul_right (c : R) (x y : SmirnovAlgebra R) : odot x (c • y) = c • odot x y := by
  rw [odot_comm, odot_smul_left, odot_comm]

/-- Multiplication $x y = x \odot y + \frac{1}{2}[x, y]$ on `SmirnovAlgebra R`. -/
instance instMul : Mul (SmirnovAlgebra R) :=
  ⟨fun x y ↦ odot x y + ⅟(2 : R) • bracket x y⟩

/-- Evaluates multiplication `x * y` as `odot x y + ⅟2 • bracket x y`. -/
theorem mul_def (x y : SmirnovAlgebra R) : x * y = odot x y + ⅟(2 : R) • bracket x y := rfl

@[simp, grind =] theorem mul_h (x y : SmirnovAlgebra R) :
    (x * y).h = (odot x y).h + ⅟(2 : R) • (bracket x y).h := rfl

@[simp, grind =] theorem mul_s (x y : SmirnovAlgebra R) :
    (x * y).s = (odot x y).s + ⅟(2 : R) • (bracket x y).s := rfl

/-- The commutator $x y - y x$ in `SmirnovAlgebra R` equals `bracket x y`. -/
theorem commutator_eq_bracket (x y : SmirnovAlgebra R) : x * y - y * x = bracket x y := by
  rw [mul_def, mul_def, odot_comm y x, bracket_swap x y, smul_neg]
  calc
    (odot x y + ⅟(2 : R) • bracket x y) - (odot x y + -(⅟(2 : R) • bracket x y))
      = (2 : R) • (⅟(2 : R) • bracket x y) := by rw [two_smul]; abel
    _ = ((2 : R) * ⅟(2 : R)) • bracket x y := by rw [smul_smul]
    _ = bracket x y := by rw [mul_invOf_self, one_smul]

/-- The unit matrix $e = -\frac{1}{16} I_7 \in H$ (`oneMatrix`), representing
$-\frac{1}{16} \sum_{i=2}^8 e_i \otimes e_i$. -/
def oneMatrix : SmirnovSym R where
  val i j := if i = j then -(⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) else 0
  symm i j := by by_cases hij : i = j <;> simp [hij, eq_comm]

@[simp, grind =] theorem oneMatrix_apply (i j : Fin 7) :
    oneMatrix.val i j =
      if i = j then -(⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) else 0 := rfl

/-- The multiplicative identity $1 = (e, 0)$ of `SmirnovAlgebra R`. -/
instance instOne : One (SmirnovAlgebra R) := ⟨⟨oneMatrix, 0⟩⟩

@[simp, grind =] theorem one_h : (1 : SmirnovAlgebra R).h = oneMatrix := rfl

@[simp, grind =] theorem one_s : (1 : SmirnovAlgebra R).s = 0 := rfl

/-- Additive commutative group with one structure on `SmirnovAlgebra R`. -/
instance instAddCommGroupWithOne : AddCommGroupWithOne (SmirnovAlgebra R) where
  __ := (inferInstance : AddCommGroup (SmirnovAlgebra R))
  one := 1

private lemma sixteen_mul_inv16 :
    (16 : R) * (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) = 1 := by
  have h : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  calc _ = ((2 : R) * ⅟(2 : R)) ^ 4 := by ring
    _ = 1 := by rw [h]; ring

private lemma odotSH_oneMatrix (s : ImagOct R) : odotSH s oneMatrix = s := by
  ext r
  let inv16 : R := ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)
  simp only [odotSH_apply, oneMatrix_apply, ↓reduceIte]
  have htr : (∑ _ : Fin 7, -inv16) = -(7 : R) * inv16 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrow : (∑ i : Fin 7, (if r = i then -inv16 else 0) * s.toFun i) = -inv16 * s.toFun r := by
    simp
  change -(2 : R) * (∑ _ : Fin 7, -inv16) * s.toFun r -
    (2 : R) * (∑ i : Fin 7, (if r = i then -inv16 else 0) * s.toFun i) = s.toFun r
  rw [htr, hrow]
  calc _ = ((16 : R) * inv16) * s.toFun r := by ring
    _ = s.toFun r := by rw [sixteen_mul_inv16, one_mul]

private lemma bracketSH_oneMatrix (s : ImagOct R) : bracketSH s oneMatrix = 0 := by
  ext p q
  let c : R := -(⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R))
  simp only [bracketSH_apply, oneMatrix_apply, SmirnovSym.zero_val]
  change ∑ k : Fin 7, ∑ i : Fin 7,
      ((2 : R) * (octStruct k i p : R) * (if i = q then c else 0) +
       (2 : R) * (octStruct k i q : R) * (if i = p then c else 0)) * s.toFun k = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single q (fun i _ hiq ↦ by simp [hiq]) (fun hq ↦ (hq (Finset.mem_univ q)).elim),
    Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip]) (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
  simp only [↓reduceIte]
  have hqp : octStruct k q p = -octStruct k p q := by
    rw [← octStruct_cycle k q p, octStruct_swap p q k, octStruct_cycle k p q]
  rw [hqp, Int.cast_neg]; ring

private lemma bracketHH_oneMatrix (M : SmirnovSym R) : bracketHH M oneMatrix = 0 := by
  ext r
  let c : R := -(⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R))
  simp only [bracketHH_apply, oneMatrix_apply, ImagOct.zero_toFun]
  change ∑ j : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7,
      -(8 : R) * M.val j i * (if i = l then c else 0) * (octStruct j l r : R) = 0
  have hinner (j : Fin 7) : (∑ i : Fin 7, ∑ l : Fin 7,
      -(8 : R) * M.val j i * (if i = l then c else 0) * (octStruct j l r : R)) =
      ∑ l : Fin 7, -(8 : R) * M.val j l * c * (octStruct j l r : R) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by simp
  simp_rw [hinner]
  let S : R := ∑ j : Fin 7, ∑ l : Fin 7, -(8 : R) * M.val j l * c * (octStruct j l r : R)
  change S = 0
  have hneg : S = -S := by
    dsimp only [S]; conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.symm j l, octStruct_swap l j r, Int.cast_neg]; ring
  have h2 : (2 : R) * S = 0 := by rw [two_mul, ← add_neg_cancel S]; exact congrArg (S + ·) hneg
  simpa [← mul_assoc, invOf_mul_self] using congrArg (⅟(2 : R) * ·) h2

private lemma odotHH_oneMatrix (M : SmirnovSym R) : odotHH M oneMatrix = M := by
  ext p q; simp only [odotHH_apply, oneMatrix_apply]
  let inv16 : R := ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)
  let c : R := -inv16
  have htr : (∑ i : Fin 7, if i = i then c else 0) = (7 : R) * c := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkl (i j : Fin 7) : (∑ k : Fin 7, ∑ l : Fin 7,
      M.val i j * (if k = l then c else 0) * (octStruct i k p : R) * (octStruct j l q : R)) =
      c * M.val i j * ∑ k : Fin 7, (octStruct i k p : R) * (octStruct j k q : R) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; simp; ring
  have hquad : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      M.val i j * (if k = l then c else 0) * (octStruct i k p : R) * (octStruct j l q : R)) =
      c * ((∑ i : Fin 7, M.val i i) * (if p = q then 1 else 0) - M.val p q) := by
    simp_rw [hkl]
    have hswap : (∑ i : Fin 7, ∑ j : Fin 7,
        c * M.val i j * ∑ k : Fin 7, (octStruct i k p : R) * (octStruct j k q : R)) =
        ∑ i : Fin 7, ∑ j : Fin 7,
          c * M.val i j * ∑ k : Fin 7, (octStruct j k p : R) * (octStruct i k q : R) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [M.symm i j]
    have h2 : (2 : R) * (∑ i : Fin 7, ∑ j : Fin 7,
        c * M.val i j * ∑ k : Fin 7, (octStruct i k p : R) * (octStruct j k q : R)) =
        (2 : R) * (c * ((∑ i : Fin 7, M.val i i) * (if p = q then 1 else 0) - M.val p q)) := by
      have hfactor : (∑ i : Fin 7, ((∑ j : Fin 7,
          c * M.val i j * ∑ k : Fin 7, (octStruct i k p : R) * (octStruct j k q : R)) +
          ∑ j : Fin 7, c * M.val i j * ∑ k : Fin 7,
            (octStruct j k p : R) * (octStruct i k q : R))) =
          c * ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
            M.val i j * ((octStruct i k p : R) * (octStruct j k q : R) +
              (octStruct j k p : R) * (octStruct i k q : R)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [two_mul, congrArg (_ + ·) hswap, ← Finset.sum_add_distrib, hfactor, odotHH_oneMatrix_quad]
      ring
    simpa [mul_assoc, invOf_mul_self] using congrArg (⅟(2 : R) * ·) h2
  change (2 : R) * (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      M.val i j * (if k = l then c else 0) * (octStruct i k p : R) * (octStruct j l q : R)) -
    (2 : R) * (∑ i : Fin 7, M.val i i) * (if p = q then c else 0) -
    (2 : R) * (∑ i : Fin 7, if i = i then c else 0) * M.val p q = M.val p q
  rw [hquad, htr, show (if p = q then c else 0) = c * (if p = q then (1 : R) else 0) from
    by by_cases hpq : p = q <;> simp [hpq]]
  calc _ = ((16 : R) * inv16) * M.val p q := by dsimp [c]; ring
    _ = M.val p q := by rw [sixteen_mul_inv16, one_mul]

/-- Unital nonassociative ring structure on `SmirnovAlgebra R` when `2` is invertible. -/
instance instNonAssocRing : NonAssocRing (SmirnovAlgebra R) where
  __ := (inferInstance : AddCommGroupWithOne (SmirnovAlgebra R))
  left_distrib x y z := by
    rw [mul_def, mul_def, mul_def, odot_add_right, bracket_add_right, smul_add]; abel
  right_distrib x y z := by
    rw [mul_def, mul_def, mul_def, odot_add_left, bracket_add_left, smul_add]; abel
  zero_mul y := by rw [mul_def, odot_zero_left, bracket_zero_left, smul_zero, add_zero]
  mul_zero x := by rw [mul_def, odot_zero_right, bracket_zero_right, smul_zero, add_zero]
  one_mul x := by
    rw [mul_def]
    ext
    · simp [odotHH_comm oneMatrix x.h, odotHH_oneMatrix, bracketSH_oneMatrix, bracketSH_zero_left]
    · simp [odotSH_oneMatrix, odotSH_zero_left, bracketHH_swap oneMatrix x.h, bracketHH_oneMatrix]
  mul_one x := by
    rw [mul_def]
    ext
    · simp [odotHH_oneMatrix, bracketSH_oneMatrix, bracketSH_zero_left]
    · simp [odotSH_oneMatrix, odotSH_zero_left, bracketHH_oneMatrix]

private lemma symTensor_neg_neg (u v : ImagOct R) : symTensor (-u) (-v) = symTensor u v := by
  ext p q; simp

/-- `StarRing` instance on `SmirnovAlgebra R`: `star` is an involutive antiautomorphism. -/
instance instStarRing : StarRing (SmirnovAlgebra R) where
  star_involutive x := by ext <;> simp
  star_mul x y := by
    ext
    · simp only [star_h, mul_h, odot_h, bracket_h, star_s, odotHH_comm y.h x.h,
        symTensor_neg_neg, symTensor_comm y.s x.s, bracketSH_neg_left,
        SmirnovSym.add_val, SmirnovSym.sub_val, SmirnovSym.neg_val, SmirnovSym.smul_val,
        smul_eq_mul]
      ring
    · simp only [star_s, mul_s, odot_s, bracket_s, star_h, odotSH_neg_left,
        bracketHH_swap y.h x.h, malcevBracket_neg_left, malcevBracket_neg_right,
        malcevBracket_swap y.s x.s, neg_neg, ImagOct.add_toFun, ImagOct.neg_toFun,
        ImagOct.smul_toFun, smul_eq_mul]
      ring
  star_add x y := by ext <;> simp [add_comm]

/-- Scalar multiplication commutes with right multiplication on `SmirnovAlgebra R`. -/
instance instSMulCommClass : SMulCommClass R (SmirnovAlgebra R) (SmirnovAlgebra R) where
  smul_comm c x y := by
    change c • (x * y) = x * (c • y)
    rw [mul_def, mul_def, odot_smul_right, bracket_smul_right, smul_add, smul_comm]

/-- Scalar multiplication associates with left multiplication on `SmirnovAlgebra R`. -/
instance instIsScalarTower : IsScalarTower R (SmirnovAlgebra R) (SmirnovAlgebra R) where
  smul_assoc c x y := by
    change (c • x) * y = c • (x * y)
    rw [mul_def, mul_def, odot_smul_left, bracket_smul_left, smul_add, smul_comm]

/-- Nontriviality of `SmirnovAlgebra R` whenever `R` is nontrivial and `2` is invertible. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SmirnovAlgebra R) :=
  ⟨⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun z : SmirnovAlgebra R ↦ z.h.val 0 0) h
    simp only [zero_h, SmirnovSym.zero_val, one_h, oneMatrix_apply, ↓reduceIte] at h0
    have h16 := congrArg ((16 : R) * ·) h0
    rw [mul_zero, mul_neg, sixteen_mul_inv16] at h16
    exact one_ne_zero (neg_eq_zero.mp h16.symm)⟩⟩

end InvertibleTwo

end Operations

/-! ### 5. Concrete witnesses over `ℚ` -/

/-- Dimension witness over `ℚ`: `Module.finrank ℚ (SmirnovAlgebra ℚ) = 35`. -/
theorem finrank_smirnovAlgebra_rat : Module.finrank ℚ (SmirnovAlgebra ℚ) = 35 :=
  finrank_smirnovAlgebra ℚ

/-- Non-commutativity witness on `SmirnovAlgebra R` whenever `[Nontrivial R]` and
`[Invertible (2 : R)]`: `ofS e_0 * ofS e_1 ≠ ofS e_1 * ofS e_0`. -/
theorem not_commutative_smirnovAlgebra {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] : ∃ x y : SmirnovAlgebra R, x * y ≠ y * x := by
  refine ⟨ofS (ImagOct.basisVec 0), ofS (ImagOct.basisVec 1), fun h ↦ ?_⟩
  have hcomm := sub_eq_zero.mpr h; rw [commutator_eq_bracket] at hcomm
  have hs := congrArg (fun z : SmirnovAlgebra R ↦ z.s.toFun 2) hcomm
  simp only [bracket_s, ofS_h, ofS_s, zero_s, bracketHH_zero_left,
    ImagOct.zero_toFun, zero_add, malcevBracket_explicit, ImagOct.basisVec_toFun] at hs
  have h2 : (2 : R) = 0 := by simpa using hs
  have h1 := congrArg (⅟(2 : R) * ·) h2; rw [invOf_mul_self, mul_zero] at h1
  exact one_ne_zero h1

/-- Non-associativity witness on `SmirnovAlgebra R` whenever `[Nontrivial R]` and
`[Invertible (2 : R)]`: `(ofS e_0 * ofS e_1) * ofS e_3 ≠ ofS e_0 * (ofS e_1 * ofS e_3)`. -/
theorem not_associative_smirnovAlgebra {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] : ∃ x y z : SmirnovAlgebra R, (x * y) * z ≠ x * (y * z) := by
  refine ⟨ofS (ImagOct.basisVec 0), ofS (ImagOct.basisVec 1), ofS (ImagOct.basisVec 3), fun h ↦ ?_⟩
  have h5 := congrArg (fun w : SmirnovAlgebra R ↦ w.s.toFun 5) h
  have hlhs : ((ofS (ImagOct.basisVec (R := R) 0) * ofS (ImagOct.basisVec 1)) *
      ofS (ImagOct.basisVec 3)).s.toFun 5 = -(1 : R) := by
    simp only [mul_s, mul_h, odot_s, odot_h, bracket_s, bracket_h, ofS_h, ofS_s,
      odotHH_zero_left, odotSH_zero_right, bracketHH_zero_right, bracketSH_zero_right,
      zero_add, add_zero, sub_zero, smul_zero, ImagOct.add_toFun, ImagOct.smul_toFun,
      smul_eq_mul, odotSH_apply, symTensor_apply, malcevBracket_explicit, ImagOct.basisVec_toFun,
      Fin.sum_univ_seven]; norm_num
  have hrhs : (ofS (ImagOct.basisVec (R := R) 0) *
      (ofS (ImagOct.basisVec 1) * ofS (ImagOct.basisVec 3))).s.toFun 5 = (1 : R) := by
    simp only [mul_s, mul_h, odot_s, odot_h, bracket_s, bracket_h, ofS_h, ofS_s,
      odotHH_zero_left, odotSH_zero_right, bracketHH_zero_left, bracketHH_zero_right,
      bracketSH_zero_right, zero_add, add_zero, sub_zero, smul_zero, ImagOct.add_toFun,
      ImagOct.smul_toFun, smul_eq_mul, odotSH_apply, symTensor_apply, malcevBracket_explicit,
      ImagOct.basisVec_toFun, Fin.sum_univ_seven]; norm_num
  rw [hlhs, hrhs] at h5
  have h2 : (2 : R) = 0 := by rw [show (2 : R) = 1 - -1 by ring, h5, sub_self]
  have h1 := congrArg (⅟(2 : R) * ·) h2; rw [invOf_mul_self, mul_zero] at h1
  exact one_ne_zero h1

end SmirnovAlgebra
end StructurableAlgebra
