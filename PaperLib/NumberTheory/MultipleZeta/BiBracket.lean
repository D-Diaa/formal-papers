module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Bi-Brackets, the Bi-Stuffle Algebra, and Combinatorial Bi-Multiple Eisenstein Series

Algebraic and combinatorial infrastructure for bi-brackets, the bi-stuffle algebra, and
Bachmann–Burmester combinatorial bi-multiple Eisenstein series:

1. **Bi-stuffle algebra `MultipleZeta.BiStuffleAlgebra`** on `List (ℕ+ × ℕ) →₀ ℚ`, equipped with
   Mathlib `CommRing` and `Algebra ℚ` instances for the recursive product
   $(k_1, m_1) u * (k_2, m_2) v = (k_1, m_1)(u * (k_2, m_2) v) + (k_2, m_2)((k_1, m_1) u * v) +
   (k_1 + k_2, m_1 + m_2)(u * v)$, basis elements `ofBiWord`, `biConsLinear`, `biLiftLinear`,
   counit `biCounitAlgHom`, and weights `biWordWeight`, `posWordWeight`.
2. **Stanley partitions, bi-brackets, brackets, and weight filtrations**: `stanleyPartitions`,
   `biBracket`, `bracket`, `biBracketSpan`, `bracketSpan`, `biBracketWeightFiltration`, and
   `bracketWeightFiltration`.
3. **Depth-1 combinatorial bi-MES and swap-invariance**: `cmesDepthOneConst`, `cmesDepthOne`,
   `cmesGenCoeff`, `cmesSwapGenCoeff`, `IsCombinatorialMESMorphism`, and the strong
   induction theorem `span_range_map_zero_eq_bracketSpan_of_leading`.

## Main declarations

- `MultipleZeta.BiStuffleAlgebra`, `MultipleZeta.BiStuffleAlgebra.ofBiWord`,
  `MultipleZeta.BiStuffleAlgebra.biLiftLinear`, `MultipleZeta.BiStuffleAlgebra.biConsLinear`,
  `MultipleZeta.BiStuffleAlgebra.instCommRing`, `MultipleZeta.BiStuffleAlgebra.instAlgebra`,
  `MultipleZeta.BiStuffleAlgebra.ofBiWord_cons_mul_ofBiWord_cons`,
  `MultipleZeta.BiStuffleAlgebra.biCounitAlgHom`.
- `MultipleZeta.biWordWeight`, `MultipleZeta.posWordWeight`, `MultipleZeta.stanleyPartitions`,
  `MultipleZeta.biBracket`, `MultipleZeta.bracket`, `MultipleZeta.biBracketSpan`,
  `MultipleZeta.bracketSpan`, `MultipleZeta.biBracketWeightFiltration`,
  `MultipleZeta.bracketWeightFiltration`.
- `MultipleZeta.cmesDepthOneConst`, `MultipleZeta.cmesDepthOne`, `MultipleZeta.cmesGenCoeff`,
  `MultipleZeta.cmesSwapGenCoeff`, `MultipleZeta.IsCombinatorialMESMorphism`,
  `MultipleZeta.span_range_map_zero_eq_bracketSpan_of_leading`.
-/

@[expose] public section

namespace MultipleZeta

/-! ### Section 1: The Bi-Stuffle Algebra `BiStuffleAlgebra` -/

/-- The bi-stuffle algebra $(\mathbb{Q}\langle\mathcal{Y}^{\mathrm{bi}}\rangle, *)$ on words in the
alphabet $\mathbb{N}_+ \times \mathbb{N}$, carried by finitely supported functions
`List (ℕ+ × ℕ) →₀ ℚ`. Wrapped as a structure so its bi-stuffle multiplication carries canonical
`CommRing` and `Algebra ℚ` instances without conflicting with pointwise multiplication on
`Finsupp`. -/
structure BiStuffleAlgebra where
  /-- Construct an element of `BiStuffleAlgebra` from a finitely supported function on bi-words. -/
  ofFinsupp ::
  /-- The underlying finitely supported function `List (ℕ+ × ℕ) →₀ ℚ`. -/
  toFinsupp : List (ℕ+ × ℕ) →₀ ℚ

namespace BiStuffleAlgebra

section ModuleStructure

@[ext]
lemma ext {x y : BiStuffleAlgebra} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

@[simp] lemma toFinsupp_ofFinsupp (f : List (ℕ+ × ℕ) →₀ ℚ) :
    (ofFinsupp f).toFinsupp = f := rfl

@[simp] lemma ofFinsupp_toFinsupp (x : BiStuffleAlgebra) : ofFinsupp x.toFinsupp = x := rfl

/-- The coefficient of a bi-index word `w : List (ℕ+ × ℕ)` in `x : BiStuffleAlgebra`. -/
def coeff (x : BiStuffleAlgebra) (w : List (ℕ+ × ℕ)) : ℚ := x.toFinsupp w

lemma coeff_def (x : BiStuffleAlgebra) (w : List (ℕ+ × ℕ)) : x.coeff w = x.toFinsupp w := rfl

/-- Two elements of `BiStuffleAlgebra` are equal iff all their word coefficients agree. -/
lemma ext_coeff {x y : BiStuffleAlgebra} (h : ∀ w : List (ℕ+ × ℕ), x.coeff w = y.coeff w) :
    x = y := ext (Finsupp.ext h)

/-- The finite support of an element of `BiStuffleAlgebra`. -/
def support (x : BiStuffleAlgebra) : Finset (List (ℕ+ × ℕ)) := x.toFinsupp.support

lemma support_def (x : BiStuffleAlgebra) : x.support = x.toFinsupp.support := rfl

@[simp] lemma mem_support_iff (x : BiStuffleAlgebra) (w : List (ℕ+ × ℕ)) :
    w ∈ x.support ↔ x.coeff w ≠ 0 := Finsupp.mem_support_iff

/-- Zero element of `BiStuffleAlgebra`. -/
instance instZero : Zero BiStuffleAlgebra := ⟨ofFinsupp 0⟩

@[simp] lemma toFinsupp_zero : (0 : BiStuffleAlgebra).toFinsupp = 0 := rfl

@[simp] lemma coeff_zero (w : List (ℕ+ × ℕ)) : (0 : BiStuffleAlgebra).coeff w = 0 := rfl

/-- Pointwise scalar multiplication on `BiStuffleAlgebra` for any `SMulZeroClass S ℚ`. -/
noncomputable instance instSMulZeroClass {S : Type*} [SMulZeroClass S ℚ] :
    SMulZeroClass S BiStuffleAlgebra where
  smul c x := ofFinsupp (c • x.toFinsupp)
  smul_zero c := ext (smul_zero c)

@[simp] lemma toFinsupp_smul {S : Type*} [SMulZeroClass S ℚ] (c : S) (x : BiStuffleAlgebra) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

@[simp] lemma coeff_smul {S : Type*} [SMulZeroClass S ℚ] (c : S) (x : BiStuffleAlgebra)
    (w : List (ℕ+ × ℕ)) : (c • x).coeff w = c • x.coeff w := rfl

/-- Additive commutative group structure on `BiStuffleAlgebra`. -/
noncomputable instance instAddCommGroup : AddCommGroup BiStuffleAlgebra where
  add x y := ofFinsupp (x.toFinsupp + y.toFinsupp)
  neg x := ofFinsupp (-x.toFinsupp)
  sub x y := ofFinsupp (x.toFinsupp - y.toFinsupp)
  add_assoc x y z := ext (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := ext (zero_add x.toFinsupp)
  add_zero x := ext (add_zero x.toFinsupp)
  nsmul n x := n • x
  nsmul_zero x := ext (zero_smul ℕ x.toFinsupp)
  nsmul_succ n x := ext (succ_nsmul x.toFinsupp n)
  zsmul n x := n • x
  zsmul_zero' x := ext (zero_smul ℤ x.toFinsupp)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := ext (neg_add_cancel x.toFinsupp)
  add_comm x y := ext (add_comm x.toFinsupp y.toFinsupp)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toFinsupp y.toFinsupp)

@[simp] lemma toFinsupp_add (x y : BiStuffleAlgebra) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] lemma toFinsupp_neg (x : BiStuffleAlgebra) : (-x).toFinsupp = -x.toFinsupp := rfl

@[simp] lemma toFinsupp_sub (x y : BiStuffleAlgebra) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp] lemma coeff_add (x y : BiStuffleAlgebra) (w : List (ℕ+ × ℕ)) :
    (x + y).coeff w = x.coeff w + y.coeff w := rfl

@[simp] lemma coeff_neg (x : BiStuffleAlgebra) (w : List (ℕ+ × ℕ)) :
    (-x).coeff w = -x.coeff w := rfl

@[simp] lemma coeff_sub (x y : BiStuffleAlgebra) (w : List (ℕ+ × ℕ)) :
    (x - y).coeff w = x.coeff w - y.coeff w := rfl

/-- `ℚ`-module structure on `BiStuffleAlgebra`. -/
noncomputable instance instModule : Module ℚ BiStuffleAlgebra where
  one_smul x := ext (one_smul ℚ x.toFinsupp)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.toFinsupp)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.toFinsupp y.toFinsupp)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.toFinsupp)
  zero_smul x := ext (zero_smul ℚ x.toFinsupp)

/-- The `ℚ`-linear equivalence between `BiStuffleAlgebra` and `List (ℕ+ × ℕ) →₀ ℚ`. -/
noncomputable def toFinsuppLinearEquiv : BiStuffleAlgebra ≃ₗ[ℚ] (List (ℕ+ × ℕ) →₀ ℚ) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toFinsuppLinearEquiv_apply (x : BiStuffleAlgebra) :
    toFinsuppLinearEquiv x = x.toFinsupp := rfl

@[simp] lemma toFinsuppLinearEquiv_symm_apply (f : List (ℕ+ × ℕ) →₀ ℚ) :
    toFinsuppLinearEquiv.symm f = ofFinsupp f := rfl

/-- The basis element of `BiStuffleAlgebra` corresponding to a bi-index word
`w : List (ℕ+ × ℕ)`. -/
noncomputable def ofBiWord (w : List (ℕ+ × ℕ)) : BiStuffleAlgebra :=
  ofFinsupp (Finsupp.single w 1)

/-- Multiplicative identity in `BiStuffleAlgebra`, given by the empty word `[]`. -/
noncomputable instance instOne : One BiStuffleAlgebra := ⟨ofBiWord []⟩

@[simp] lemma ofBiWord_nil : ofBiWord [] = 1 := rfl

@[simp] lemma toFinsupp_ofBiWord (w : List (ℕ+ × ℕ)) :
    (ofBiWord w).toFinsupp = Finsupp.single w 1 := rfl

@[simp] lemma toFinsupp_one : (1 : BiStuffleAlgebra).toFinsupp = Finsupp.single [] 1 := rfl

@[simp] lemma coeff_ofBiWord (u w : List (ℕ+ × ℕ)) :
    (ofBiWord u).coeff w = if u = w then 1 else 0 := by
  change Finsupp.single u (1 : ℚ) w = _; rw [Finsupp.single_apply]

lemma coeff_ofBiWord_self (w : List (ℕ+ × ℕ)) : (ofBiWord w).coeff w = 1 :=
  Finsupp.single_eq_same

lemma coeff_ofBiWord_of_ne {u w : List (ℕ+ × ℕ)} (h : u ≠ w) : (ofBiWord u).coeff w = 0 :=
  Finsupp.single_eq_of_ne h.symm

@[simp] lemma coeff_one (w : List (ℕ+ × ℕ)) :
    (1 : BiStuffleAlgebra).coeff w = if w = [] then 1 else 0 := by
  rcases w with _ | ⟨a, u⟩ <;> simp [← ofBiWord_nil]

/-- Non-vacuity witness: `BiStuffleAlgebra` is nontrivial (`1 ≠ 0`). -/
noncomputable instance instNontrivial : Nontrivial BiStuffleAlgebra :=
  ⟨⟨1, 0, fun h ↦ by simpa using congrArg (fun x : BiStuffleAlgebra ↦ x.coeff []) h⟩⟩

/-- Every element of `BiStuffleAlgebra` is the finite sum over its support of its coefficients
times the corresponding basis words. -/
lemma eq_sum_support (x : BiStuffleAlgebra) :
    x = ∑ w ∈ x.support, x.coeff w • ofBiWord w := by
  apply ext
  change x.toFinsupp = toFinsuppLinearEquiv (∑ w ∈ x.support, x.coeff w • ofBiWord w)
  rw [map_sum]
  simp only [toFinsuppLinearEquiv_apply, toFinsupp_smul, toFinsupp_ofBiWord, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  exact (Finsupp.sum_single x.toFinsupp).symm

/-- Linear induction principle on `BiStuffleAlgebra`. -/
@[elab_as_elim]
lemma induction_linear {motive : BiStuffleAlgebra → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul_ofBiWord : ∀ w (c : ℚ), motive (c • ofBiWord w)) (x : BiStuffleAlgebra) :
    motive x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f₁ f₂ ih₁ ih₂ => exact add (ofFinsupp f₁) (ofFinsupp f₂) ih₁ ih₂
  | single w c =>
    have h : ofFinsupp (Finsupp.single w c) = c • ofBiWord w :=
      ext (by simp [Finsupp.smul_single])
    rw [h]; exact smul_ofBiWord w c

/-- Universal property of `BiStuffleAlgebra` as the free `ℚ`-module on `List (ℕ+ × ℕ)`: any map
`List (ℕ+ × ℕ) → M` into a `ℚ`-module `M` extends uniquely to a `ℚ`-linear map
`BiStuffleAlgebra →ₗ[ℚ] M`. -/
noncomputable def biLiftLinear {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List (ℕ+ × ℕ) → M) : BiStuffleAlgebra →ₗ[ℚ] M :=
  (Finsupp.lift M ℚ (List (ℕ+ × ℕ)) f).comp toFinsuppLinearEquiv.toLinearMap

@[simp] lemma biLiftLinear_ofBiWord {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List (ℕ+ × ℕ) → M) (w : List (ℕ+ × ℕ)) :
    biLiftLinear f (ofBiWord w) = f w := by
  change (Finsupp.single w (1 : ℚ)).sum (fun x r ↦ r • f x) = f w; simp

/-- Two `ℚ`-linear maps out of `BiStuffleAlgebra` are equal iff they agree on all basis words
`ofBiWord w`. -/
lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : BiStuffleAlgebra →ₗ[ℚ] M}
    (h : ∀ w : List (ℕ+ × ℕ), f (ofBiWord w) = g (ofBiWord w)) : f = g := by
  ext x
  induction x using induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | smul_ofBiWord w _ => simp [h w]

/-- The `ℚ`-linear endomorphism on `BiStuffleAlgebra` prepending a letter `a : ℕ+ × ℕ` to each
bi-index word. -/
noncomputable def biConsLinear (a : ℕ+ × ℕ) : BiStuffleAlgebra →ₗ[ℚ] BiStuffleAlgebra :=
  biLiftLinear fun w ↦ ofBiWord (a :: w)

@[simp] lemma biConsLinear_ofBiWord (a : ℕ+ × ℕ) (w : List (ℕ+ × ℕ)) :
    biConsLinear a (ofBiWord w) = ofBiWord (a :: w) :=
  biLiftLinear_ofBiWord (fun w ↦ ofBiWord (a :: w)) w

end ModuleStructure

section AlgebraStructure

private noncomputable def mulBiWord : List (ℕ+ × ℕ) → List (ℕ+ × ℕ) → BiStuffleAlgebra
  | [], v => ofBiWord v
  | a :: u, [] => ofBiWord (a :: u)
  | a :: u, b :: v =>
    biConsLinear a (mulBiWord u (b :: v)) + biConsLinear b (mulBiWord (a :: u) v) +
      biConsLinear (a.1 + b.1, a.2 + b.2) (mulBiWord u v)

private lemma mulBiWord_nil (u : List (ℕ+ × ℕ)) : mulBiWord u [] = ofBiWord u := by
  cases u <;> rw [mulBiWord]

private lemma mulBiWord_comm (u v : List (ℕ+ × ℕ)) : mulBiWord u v = mulBiWord v u := by
  induction u, v using mulBiWord.induct with
  | case1 v => rw [mulBiWord, mulBiWord_nil]
  | case2 a u => rw [mulBiWord_nil, mulBiWord]
  | case3 a u b v ih1 ih2 ih3 =>
    rw [mulBiWord, mulBiWord, ih1, ih2, ih3, add_comm a.1 b.1, add_comm a.2 b.2]; abel

private noncomputable def mulBiLinear :
    BiStuffleAlgebra →ₗ[ℚ] BiStuffleAlgebra →ₗ[ℚ] BiStuffleAlgebra :=
  biLiftLinear fun u ↦ biLiftLinear fun v ↦ mulBiWord u v

/-- Bi-stuffle multiplication on `BiStuffleAlgebra`. -/
@[no_expose] noncomputable instance instMul : Mul BiStuffleAlgebra :=
  ⟨fun x y ↦ mulBiLinear x y⟩

private lemma ofBiWord_mul_ofBiWord (u v : List (ℕ+ × ℕ)) :
    ofBiWord u * ofBiWord v = mulBiWord u v := by
  change mulBiLinear (ofBiWord u) (ofBiWord v) = mulBiWord u v
  rw [mulBiLinear, biLiftLinear_ofBiWord, biLiftLinear_ofBiWord]

private lemma mul_add' (x y z : BiStuffleAlgebra) : x * (y + z) = x * y + x * z :=
  map_add (mulBiLinear x) y z

private lemma add_mul' (x y z : BiStuffleAlgebra) : (x + y) * z = x * z + y * z :=
  LinearMap.add_apply (mulBiLinear x) (mulBiLinear y) z ▸
    congrArg (fun f ↦ f z) (map_add mulBiLinear x y)

private lemma zero_mul' (x : BiStuffleAlgebra) : 0 * x = 0 :=
  congrArg (fun f ↦ f x) (map_zero mulBiLinear)

private lemma mul_zero' (x : BiStuffleAlgebra) : x * 0 = 0 := map_zero (mulBiLinear x)

private lemma smul_mul' (c : ℚ) (x y : BiStuffleAlgebra) : (c • x) * y = c • (x * y) :=
  congrArg (fun f ↦ f y) (map_smul mulBiLinear c x)

private lemma mul_smul' (c : ℚ) (x y : BiStuffleAlgebra) : x * (c • y) = c • (x * y) :=
  map_smul (mulBiLinear x) c y

private lemma one_mul' (x : BiStuffleAlgebra) : 1 * x = x :=
  LinearMap.congr_fun
    (linearMap_ext (f := mulBiLinear 1) (g := LinearMap.id) fun v ↦ by
      change ofBiWord [] * ofBiWord v = ofBiWord v; rw [ofBiWord_mul_ofBiWord, mulBiWord]) x

private lemma mul_one' (x : BiStuffleAlgebra) : x * 1 = x :=
  LinearMap.congr_fun
    (linearMap_ext (f := mulBiLinear.flip 1) (g := LinearMap.id) fun u ↦ by
      change ofBiWord u * ofBiWord [] = ofBiWord u; rw [ofBiWord_mul_ofBiWord, mulBiWord_nil]) x

/-- Recursive bi-stuffle multiplication law on two non-empty words `a :: u` and `b :: v`:
$(k_1, m_1) u * (k_2, m_2) v = (k_1, m_1)(u * (k_2, m_2) v) + (k_2, m_2)((k_1, m_1) u * v) +
(k_1 + k_2, m_1 + m_2)(u * v)$. -/
@[simp] lemma ofBiWord_cons_mul_ofBiWord_cons (a b : ℕ+ × ℕ) (u v : List (ℕ+ × ℕ)) :
    ofBiWord (a :: u) * ofBiWord (b :: v) =
      biConsLinear a (ofBiWord u * ofBiWord (b :: v)) +
      biConsLinear b (ofBiWord (a :: u) * ofBiWord v) +
      biConsLinear (a.1 + b.1, a.2 + b.2) (ofBiWord u * ofBiWord v) := by
  simp only [ofBiWord_mul_ofBiWord]; rw [mulBiWord]

/-- Recursive bi-stuffle multiplication law on `biConsLinear a x * biConsLinear b y`. -/
lemma biConsLinear_mul_biConsLinear (a b : ℕ+ × ℕ) (x y : BiStuffleAlgebra) :
    biConsLinear a x * biConsLinear b y =
      biConsLinear a (x * biConsLinear b y) + biConsLinear b (biConsLinear a x * y) +
      biConsLinear (a.1 + b.1, a.2 + b.2) (x * y) := by
  induction x using induction_linear with
  | zero => simp [zero_mul']
  | add _ _ ih₁ ih₂ => simp only [map_add, add_mul', ih₁, ih₂]; abel
  | smul_ofBiWord u c₁ =>
    induction y using induction_linear with
    | zero => simp [mul_zero']
    | add _ _ ih₁ ih₂ => simp only [map_add, mul_add', ih₁, ih₂]; abel
    | smul_ofBiWord v c₂ =>
      simp only [map_smul, biConsLinear_ofBiWord, smul_mul', mul_smul',
        ofBiWord_cons_mul_ofBiWord_cons, smul_add]

private lemma mul_comm' (x y : BiStuffleAlgebra) : x * y = y * x := by
  have h : mulBiLinear = mulBiLinear.flip :=
    linearMap_ext fun u ↦ linearMap_ext fun v ↦ by
      change ofBiWord u * ofBiWord v = ofBiWord v * ofBiWord u
      rw [ofBiWord_mul_ofBiWord, ofBiWord_mul_ofBiWord, mulBiWord_comm]
  exact congrArg (fun f ↦ f x y) h

private lemma mul_assoc_words (n : ℕ) (u v w : List (ℕ+ × ℕ))
    (h : u.length + v.length + w.length = n) :
    (ofBiWord u * ofBiWord v) * ofBiWord w = ofBiWord u * (ofBiWord v * ofBiWord w) := by
  induction n using Nat.strong_induction_on generalizing u v w with
  | ind n ih =>
    rcases u with _ | ⟨a, u⟩; · simp only [ofBiWord_nil, one_mul']
    rcases v with _ | ⟨b, v⟩; · simp only [ofBiWord_nil, mul_one', one_mul']
    rcases w with _ | ⟨c, w⟩; · simp only [ofBiWord_nil, mul_one']
    subst h
    have ih_u := ih _ (by simp only [List.length_cons]; omega) u (b :: v) (c :: w) rfl
    have ih_v := ih _ (by simp only [List.length_cons]; omega) (a :: u) v (c :: w) rfl
    have ih_w := ih _ (by simp only [List.length_cons]; omega) (a :: u) (b :: v) w rfl
    have ih_uv := ih _ (by simp only [List.length_cons]; omega) u v (c :: w) rfl
    have ih_uw := ih _ (by simp only [List.length_cons]; omega) u (b :: v) w rfl
    have ih_vw := ih _ (by simp only [List.length_cons]; omega) (a :: u) v w rfl
    have ih_uvw := ih _ (by simp only [List.length_cons]; omega) u v w rfl
    rw [ofBiWord_cons_mul_ofBiWord_cons b c v w, mul_add', mul_add'] at ih_u
    rw [ofBiWord_cons_mul_ofBiWord_cons a b u v, add_mul', add_mul'] at ih_w
    rw [ofBiWord_cons_mul_ofBiWord_cons a b u v, ofBiWord_cons_mul_ofBiWord_cons b c v w,
      ← biConsLinear_ofBiWord c w, ← biConsLinear_ofBiWord a u]
    simp only [add_mul', mul_add', biConsLinear_mul_biConsLinear]
    simp only [biConsLinear_ofBiWord]
    rw [ih_u, ← ih_w, ih_v, ih_uv, ih_uw, ih_vw, ih_uvw,
      add_assoc a.1 b.1 c.1, add_assoc a.2 b.2 c.2]
    simp only [map_add]; abel

private lemma mul_assoc' (x y z : BiStuffleAlgebra) : (x * y) * z = x * (y * z) := by
  induction x using induction_linear with
  | zero => simp [zero_mul']
  | add _ _ ih₁ ih₂ => simp [add_mul', ih₁, ih₂]
  | smul_ofBiWord u c₁ =>
    induction y using induction_linear with
    | zero => simp [zero_mul', mul_zero']
    | add _ _ ih₁ ih₂ => simp [add_mul', mul_add', ih₁, ih₂]
    | smul_ofBiWord v c₂ =>
      induction z using induction_linear with
      | zero => simp [mul_zero']
      | add _ _ ih₁ ih₂ => simp [mul_add', ih₁, ih₂]
      | smul_ofBiWord w c₃ =>
        simp only [smul_mul', mul_smul', smul_smul]; rw [mul_assoc_words _ u v w rfl, mul_assoc]

/-- Commutative ring structure on `BiStuffleAlgebra`. -/
noncomputable instance instCommRing : CommRing BiStuffleAlgebra where
  left_distrib x y z := by exact mul_add' x y z
  right_distrib x y z := by exact add_mul' x y z
  zero_mul x := by exact zero_mul' x
  mul_zero x := by exact mul_zero' x
  mul_assoc x y z := by exact mul_assoc' x y z
  one_mul x := by exact one_mul' x
  mul_one x := by exact mul_one' x
  mul_comm x y := by exact mul_comm' x y

/-- `ℚ`-algebra structure on `BiStuffleAlgebra`. -/
noncomputable instance instAlgebra : Algebra ℚ BiStuffleAlgebra :=
  Algebra.ofModule (fun c x y ↦ by exact smul_mul' c x y) (fun c x y ↦ by exact mul_smul' c x y)

/-- Two `ℚ`-algebra homomorphisms out of `BiStuffleAlgebra` are equal iff they agree on all basis
words `ofBiWord w`. -/
lemma algHom_ext {S : Type*} [Semiring S] [Algebra ℚ S]
    {f g : BiStuffleAlgebra →ₐ[ℚ] S}
    (h : ∀ w : List (ℕ+ × ℕ), f (ofBiWord w) = g (ofBiWord w)) : f = g := by
  have hl : f.toLinearMap = g.toLinearMap := linearMap_ext h
  ext x; exact LinearMap.congr_fun hl x

/-- Stuffle product of two singleton bi-words:
$y_{a} * y_{b} = y_a y_b + y_b y_a + y_{a + b}$. -/
theorem ofBiWord_singleton_mul_singleton (a b : ℕ+ × ℕ) :
    ofBiWord [a] * ofBiWord [b] =
      ofBiWord [a, b] + ofBiWord [b, a] + ofBiWord [(a.1 + b.1, a.2 + b.2)] := by
  simp only [ofBiWord_cons_mul_ofBiWord_cons, ofBiWord_nil, one_mul, mul_one]
  rw [← ofBiWord_nil, biConsLinear_ofBiWord, biConsLinear_ofBiWord, biConsLinear_ofBiWord]

/-- The empty-word counit `BiStuffleAlgebra →ₗ[ℚ] ℚ` sending `[]` to `1` and non-empty words to
`0`. -/
noncomputable def biCounitLinear : BiStuffleAlgebra →ₗ[ℚ] ℚ :=
  biLiftLinear fun w ↦ if w = [] then 1 else 0

@[simp] lemma biCounitLinear_ofBiWord (w : List (ℕ+ × ℕ)) :
    biCounitLinear (ofBiWord w) = if w = [] then 1 else 0 := biLiftLinear_ofBiWord _ w

@[simp] lemma biCounitLinear_biConsLinear (a : ℕ+ × ℕ) (x : BiStuffleAlgebra) :
    biCounitLinear (biConsLinear a x) = 0 :=
  LinearMap.congr_fun
    (linearMap_ext (f := biCounitLinear.comp (biConsLinear a)) (g := 0) fun _ ↦ by simp) x

@[simp] lemma biCounitLinear_one : biCounitLinear 1 = 1 := by
  rw [← ofBiWord_nil, biCounitLinear_ofBiWord]; rfl

/-- `biCounitLinear` is multiplicative on `BiStuffleAlgebra`. -/
theorem biCounitLinear_mul (x y : BiStuffleAlgebra) :
    biCounitLinear (x * y) = biCounitLinear x * biCounitLinear y := by
  induction x using induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
  | smul_ofBiWord u c₁ =>
    induction y using induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
    | smul_ofBiWord v c₂ =>
      simp only [smul_mul_smul_comm, map_smul, smul_eq_mul]
      rcases u with _ | ⟨a, u⟩
      · simp
      · rcases v with _ | ⟨b, v⟩ <;> simp [ofBiWord_cons_mul_ofBiWord_cons]

/-- The empty-word counit bundled as a `ℚ`-algebra homomorphism `BiStuffleAlgebra →ₐ[ℚ] ℚ`. -/
noncomputable def biCounitAlgHom : BiStuffleAlgebra →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap biCounitLinear biCounitLinear_one biCounitLinear_mul

@[simp] lemma biCounitAlgHom_ofBiWord (w : List (ℕ+ × ℕ)) :
    biCounitAlgHom (ofBiWord w) = if w = [] then 1 else 0 := biCounitLinear_ofBiWord w

end AlgebraStructure

end BiStuffleAlgebra

/-! ### Section 2: Weights, Stanley Partitions, Bi-Brackets, Brackets, and Filtrations -/

section BiBracketsAndFiltrations

open PowerSeries

/-- Weight $\sum_{(k, m) \in u} (k + m)$ of a bi-index word $u \in (\mathbb{N}_+ \times
\mathbb{N})^*$. -/
def biWordWeight (u : List (ℕ+ × ℕ)) : ℕ := (u.map fun km ↦ (km.1 : ℕ) + km.2).sum

lemma biWordWeight_def (u : List (ℕ+ × ℕ)) :
    biWordWeight u = (u.map fun km ↦ (km.1 : ℕ) + km.2).sum := rfl

@[simp] lemma biWordWeight_nil : biWordWeight [] = 0 := rfl

@[simp] lemma biWordWeight_cons (km : ℕ+ × ℕ) (u : List (ℕ+ × ℕ)) :
    biWordWeight (km :: u) = (km.1 : ℕ) + km.2 + biWordWeight u := rfl

@[simp] lemma biWordWeight_append (u v : List (ℕ+ × ℕ)) :
    biWordWeight (u ++ v) = biWordWeight u + biWordWeight v := by simp [biWordWeight]

@[simp] lemma biWordWeight_eq_zero_iff (u : List (ℕ+ × ℕ)) : biWordWeight u = 0 ↔ u = [] := by
  rcases u with _ | ⟨km, u⟩
  · simp
  · simp only [biWordWeight_cons, List.cons_ne_nil, iff_false]; have := km.1.pos; omega

/-- Weight $\sum_{k \in w} k$ of a positive integer word $w \in \mathbb{N}_+^*$. -/
def posWordWeight (w : List ℕ+) : ℕ := (w.map PNat.val).sum

lemma posWordWeight_def (w : List ℕ+) : posWordWeight w = (w.map PNat.val).sum := rfl

@[simp] lemma posWordWeight_nil : posWordWeight [] = 0 := rfl

@[simp] lemma posWordWeight_cons (k : ℕ+) (w : List ℕ+) :
    posWordWeight (k :: w) = (k : ℕ) + posWordWeight w := rfl

@[simp] lemma posWordWeight_append (u v : List ℕ+) :
    posWordWeight (u ++ v) = posWordWeight u + posWordWeight v := by simp [posWordWeight]

@[simp] lemma posWordWeight_eq_zero_iff (w : List ℕ+) : posWordWeight w = 0 ↔ w = [] := by
  rcases w with _ | ⟨k, w⟩
  · simp
  · simp only [posWordWeight_cons, List.cons_ne_nil, iff_false]; have := k.pos; omega

@[simp] lemma biWordWeight_map_zero (w : List ℕ+) :
    biWordWeight (w.map (·, 0)) = posWordWeight w := by
  induction w with | nil => rfl | cons k w ih => simp [ih]

/-- The finite set $\mathcal{P}_d(N)$ of partitions of $N$ of length $d$ in Stanley coordinates
$(u, v)$ with $u_1 > \dots > u_d > 0$, $v_1, \dots, v_d > 0$, and $\sum_{i=1}^d u_i v_i = N$. -/
def stanleyPartitions (d N : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 N) ×ˢ
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 N)).filter
    fun uv ↦ StrictAnti uv.1 ∧ ∑ i : Fin d, uv.1 i * uv.2 i = N

/-- Membership characterization for `stanleyPartitions d N`. -/
@[simp] theorem mem_stanleyPartitions {d N : ℕ} {uv : (Fin d → ℕ) × (Fin d → ℕ)} :
    uv ∈ stanleyPartitions d N ↔
      StrictAnti uv.1 ∧ (∀ i : Fin d, 0 < uv.1 i) ∧ (∀ i : Fin d, 0 < uv.2 i) ∧
        ∑ i : Fin d, uv.1 i * uv.2 i = N := by
  simp only [stanleyPartitions, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine ⟨fun ⟨⟨hu, hv⟩, ha, hs⟩ ↦ ⟨ha, fun i ↦ (hu i).1, fun i ↦ (hv i).1, hs⟩,
    fun ⟨ha, hu, hv, hs⟩ ↦ ?_⟩
  have hle : ∀ i, uv.1 i * uv.2 i ≤ N := fun i ↦
    hs ▸ Finset.single_le_sum (f := fun j ↦ uv.1 j * uv.2 j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  exact ⟨⟨fun i ↦ ⟨hu i, le_trans (Nat.le_mul_of_pos_right _ (hv i)) (hle i)⟩,
    fun i ↦ ⟨hv i, le_trans (Nat.le_mul_of_pos_left _ (hu i)) (hle i)⟩⟩, ha, hs⟩

lemma stanleyPartitions_zero_zero : stanleyPartitions 0 0 = {(Fin.elim0, Fin.elim0)} := by
  ext uv; simp only [mem_stanleyPartitions, Finset.mem_singleton]
  exact ⟨fun _ ↦ by ext i <;> exact Fin.elim0 i,
    fun h ↦ h ▸ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩⟩

lemma stanleyPartitions_zero_of_pos {N : ℕ} (hN : 0 < N) : stanleyPartitions 0 N = ∅ := by
  ext uv; simp only [mem_stanleyPartitions, Finset.notMem_empty, iff_false, not_and]
  exact fun _ _ _ hs ↦ absurd hs.symm (Nat.ne_of_gt hN)

lemma stanleyPartitions_succ_zero (d : ℕ) : stanleyPartitions (d + 1) 0 = ∅ := by
  ext uv; simp only [mem_stanleyPartitions, Finset.notMem_empty, iff_false, not_and]
  intro _ hu hv hs
  have h1 := Nat.mul_pos (hu 0) (hv 0)
  have h2 := Finset.single_le_sum (f := fun i ↦ uv.1 i * uv.2 i) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (0 : Fin (d + 1)))
  omega

lemma stanleyPartitions_one_one : stanleyPartitions 1 1 = {(fun _ ↦ 1, fun _ ↦ 1)} := by
  ext uv
  simp only [mem_stanleyPartitions, Finset.mem_singleton, Prod.ext_iff, funext_iff,
    Fin.forall_fin_one, Fin.sum_univ_one]
  exact ⟨fun ⟨_, _, _, hm⟩ ↦
      ⟨Nat.eq_one_of_mul_eq_one_right hm, Nat.eq_one_of_mul_eq_one_left hm⟩,
    fun ⟨hu, hv⟩ ↦ ⟨fun i j hij ↦ by omega, by omega, by omega, by simp [hu, hv]⟩⟩

/-- The **bi-bracket** $g\binom{k_1, \dots, k_d}{m_1, \dots, m_d} \in
\mathbb{Q}\llbracket q\rrbracket$ for a bi-index word $w \in (\mathbb{N}_+ \times \mathbb{N})^*$:
$$g\binom{k_1, \dots, k_d}{m_1, \dots, m_d} =
\sum_{\substack{u_1 > \dots > u_d > 0 \\ v_1, \dots, v_d > 0}}
\frac{u_1^{m_1} v_1^{k_1 - 1}}{(k_1 - 1)!} \cdots \frac{u_d^{m_d} v_d^{k_d - 1}}{(k_d - 1)!}
q^{u_1 v_1 + \dots + u_d v_d}.$$ -/
noncomputable def biBracket (w : List (ℕ+ × ℕ)) : PowerSeries ℚ :=
  PowerSeries.mk fun N ↦
    ∑ uv ∈ stanleyPartitions w.length N,
      ∏ i : Fin w.length, ((((w[i]).1 : ℕ) - 1).factorial : ℚ)⁻¹ *
        ((uv.1 i : ℚ) ^ (w[i]).2 * (uv.2 i : ℚ) ^ (((w[i]).1 : ℕ) - 1))

lemma biBracket_def (w : List (ℕ+ × ℕ)) :
    biBracket w = PowerSeries.mk fun N ↦
      ∑ uv ∈ stanleyPartitions w.length N,
        ∏ i : Fin w.length, ((((w[i]).1 : ℕ) - 1).factorial : ℚ)⁻¹ *
          ((uv.1 i : ℚ) ^ (w[i]).2 * (uv.2 i : ℚ) ^ (((w[i]).1 : ℕ) - 1)) := rfl

@[simp] lemma coeff_biBracket (w : List (ℕ+ × ℕ)) (N : ℕ) :
    PowerSeries.coeff N (biBracket w) =
      ∑ uv ∈ stanleyPartitions w.length N,
        ∏ i : Fin w.length, ((((w[i]).1 : ℕ) - 1).factorial : ℚ)⁻¹ *
          ((uv.1 i : ℚ) ^ (w[i]).2 * (uv.2 i : ℚ) ^ (((w[i]).1 : ℕ) - 1)) :=
  PowerSeries.coeff_mk N _

@[simp] lemma biBracket_nil : biBracket [] = 1 := by
  ext N
  rw [coeff_biBracket, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · change ∑ uv ∈ stanleyPartitions 0 0, _ = 1; simp [stanleyPartitions_zero_zero]
  · change ∑ uv ∈ stanleyPartitions 0 N, _ = if N = 0 then 1 else 0
    simp [stanleyPartitions_zero_of_pos hN, Nat.ne_of_gt hN]

lemma coeff_zero_biBracket_cons (km : ℕ+ × ℕ) (w : List (ℕ+ × ℕ)) :
    PowerSeries.coeff 0 (biBracket (km :: w)) = 0 := by
  rw [coeff_biBracket]; refine Finset.sum_eq_zero fun uv huv ↦ ?_; exfalso
  have hemp : stanleyPartitions (km :: w).length 0 = ∅ := stanleyPartitions_succ_zero w.length
  rw [hemp] at huv; exact Finset.notMem_empty uv huv

/-- The **bracket** $g(k_1, \dots, k_d) = g\binom{k_1, \dots, k_d}{0, \dots, 0} \in
\mathbb{Q}\llbracket q\rrbracket$:
$$g(k_1, \dots, k_d) = \sum_{\substack{u_1 > \dots > u_d > 0 \\ v_1, \dots, v_d > 0}}
\frac{v_1^{k_1 - 1}}{(k_1 - 1)!} \cdots \frac{v_d^{k_d - 1}}{(k_d - 1)!}
q^{u_1 v_1 + \dots + u_d v_d}.$$ -/
noncomputable def bracket (w : List ℕ+) : PowerSeries ℚ := biBracket (w.map (·, 0))

lemma bracket_def (w : List ℕ+) : bracket w = biBracket (w.map (·, 0)) := rfl

@[simp] lemma bracket_nil : bracket [] = 1 := by simp [bracket]

@[simp] lemma coeff_bracket (w : List ℕ+) (N : ℕ) :
    PowerSeries.coeff N (bracket w) =
      ∑ uv ∈ stanleyPartitions w.length N,
        ∏ i : Fin w.length,
          (((w[i] : ℕ) - 1).factorial : ℚ)⁻¹ * (uv.2 i : ℚ) ^ ((w[i] : ℕ) - 1) := by
  rw [bracket, coeff_biBracket]
  have hlen : (w.map (·, (0 : ℕ))).length = w.length := List.length_map _
  refine Finset.sum_bij (fun uv _ ↦ (uv.1 ∘ Fin.cast hlen.symm, uv.2 ∘ Fin.cast hlen.symm))
    (fun uv huv ↦ ?_) (fun uv₁ _ uv₂ _ h ↦ ?_) (fun uv huv ↦ ?_) (fun uv _ ↦ ?_)
  · rcases mem_stanleyPartitions.mp huv with ⟨ha, hu, hv, hs⟩
    refine mem_stanleyPartitions.mpr ⟨fun i j hij ↦ ha (by simpa using hij),
      fun i ↦ hu _, fun i ↦ hv _, (Equiv.sum_comp (finCongr hlen.symm) _).trans hs⟩
  · rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simpa using congrFun h1 (Fin.cast hlen i)
    · simpa using congrFun h2 (Fin.cast hlen i)
  · rcases mem_stanleyPartitions.mp huv with ⟨ha, hu, hv, hs⟩
    refine ⟨(uv.1 ∘ Fin.cast hlen, uv.2 ∘ Fin.cast hlen), ?_, by ext i <;> simp⟩
    exact mem_stanleyPartitions.mpr ⟨fun i j hij ↦ ha (by simpa using hij),
      fun i ↦ hu _, fun i ↦ hv _, (Equiv.sum_comp (finCongr hlen) _).trans hs⟩
  · rw [← (finCongr hlen.symm).prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [finCongr]

/-- The $\mathbb{Q}$-subspace of $\mathbb{Q}\llbracket q\rrbracket$ spanned by all bi-brackets. -/
noncomputable def biBracketSpan : Submodule ℚ (PowerSeries ℚ) :=
  Submodule.span ℚ (Set.range biBracket)

lemma biBracketSpan_def : biBracketSpan = Submodule.span ℚ (Set.range biBracket) := rfl

lemma biBracket_mem_biBracketSpan (w : List (ℕ+ × ℕ)) : biBracket w ∈ biBracketSpan :=
  Submodule.subset_span ⟨w, rfl⟩

/-- The $\mathbb{Q}$-subspace of $\mathbb{Q}\llbracket q\rrbracket$ spanned by all brackets. -/
noncomputable def bracketSpan : Submodule ℚ (PowerSeries ℚ) :=
  Submodule.span ℚ (Set.range bracket)

lemma bracketSpan_def : bracketSpan = Submodule.span ℚ (Set.range bracket) := rfl

lemma bracket_mem_bracketSpan (w : List ℕ+) : bracket w ∈ bracketSpan :=
  Submodule.subset_span ⟨w, rfl⟩

/-- Every bracket belongs to `biBracketSpan`, so `bracketSpan ≤ biBracketSpan`. -/
theorem bracketSpan_le_biBracketSpan : bracketSpan ≤ biBracketSpan :=
  Submodule.span_le.mpr fun _ ⟨_, hw⟩ ↦ hw ▸ biBracket_mem_biBracketSpan _

/-- Weight-$\le k$ subspace of `biBracketSpan`, spanned over $\mathbb{Q}$ by all bi-brackets of
bi-weight at most $k$. -/
noncomputable def biBracketWeightFiltration (k : ℕ) : Submodule ℚ (PowerSeries ℚ) :=
  Submodule.span ℚ
    { f : PowerSeries ℚ | ∃ u : List (ℕ+ × ℕ), biWordWeight u ≤ k ∧ biBracket u = f }

lemma biBracketWeightFiltration_def (k : ℕ) :
    biBracketWeightFiltration k = Submodule.span ℚ
      { f : PowerSeries ℚ | ∃ u : List (ℕ+ × ℕ), biWordWeight u ≤ k ∧ biBracket u = f } := rfl

lemma biBracket_mem_biBracketWeightFiltration {u : List (ℕ+ × ℕ)} {k : ℕ}
    (hk : biWordWeight u ≤ k) : biBracket u ∈ biBracketWeightFiltration k :=
  Submodule.subset_span ⟨u, hk, rfl⟩

lemma biBracketWeightFiltration_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    biBracketWeightFiltration k₁ ≤ biBracketWeightFiltration k₂ :=
  Submodule.span_mono fun _ ⟨u, hu, hf⟩ ↦ ⟨u, hu.trans h, hf⟩

lemma biBracketWeightFiltration_le_biBracketSpan (k : ℕ) :
    biBracketWeightFiltration k ≤ biBracketSpan :=
  Submodule.span_mono fun _ ⟨u, _, hf⟩ ↦ ⟨u, hf⟩

/-- Weight-$\le k$ subspace of `bracketSpan`, spanned over $\mathbb{Q}$ by all brackets of weight
at most $k$. -/
noncomputable def bracketWeightFiltration (k : ℕ) : Submodule ℚ (PowerSeries ℚ) :=
  Submodule.span ℚ
    { f : PowerSeries ℚ | ∃ w : List ℕ+, posWordWeight w ≤ k ∧ bracket w = f }

lemma bracketWeightFiltration_def (k : ℕ) :
    bracketWeightFiltration k = Submodule.span ℚ
      { f : PowerSeries ℚ | ∃ w : List ℕ+, posWordWeight w ≤ k ∧ bracket w = f } := rfl

lemma bracket_mem_bracketWeightFiltration {w : List ℕ+} {k : ℕ}
    (hk : posWordWeight w ≤ k) : bracket w ∈ bracketWeightFiltration k :=
  Submodule.subset_span ⟨w, hk, rfl⟩

lemma bracketWeightFiltration_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    bracketWeightFiltration k₁ ≤ bracketWeightFiltration k₂ :=
  Submodule.span_mono fun _ ⟨w, hw, hf⟩ ↦ ⟨w, hw.trans h, hf⟩

lemma bracketWeightFiltration_le_bracketSpan (k : ℕ) :
    bracketWeightFiltration k ≤ bracketSpan :=
  Submodule.span_mono fun _ ⟨w, _, hf⟩ ↦ ⟨w, hf⟩

lemma bracketWeightFiltration_le_biBracketWeightFiltration (k : ℕ) :
    bracketWeightFiltration k ≤ biBracketWeightFiltration k :=
  Submodule.span_mono fun _ ⟨w, hw, hf⟩ ↦ ⟨w.map (·, 0), by simpa using hw, hf⟩

end BiBracketsAndFiltrations

/-! ### Section 3: Depth-1 Combinatorial Bi-MES and Swap-Invariance Predicate -/

section CombinatorialMESDefs

open PowerSeries BiStuffleAlgebra

/-- Constant term $-\delta_{m, 0}\frac{B_k}{2 \cdot k!} - \delta_{k, 1}\frac{B_{m+1}}{2(m+1)}$
of the depth-1 combinatorial bi-multiple Eisenstein series $G\binom{k}{m}$. -/
noncomputable def cmesDepthOneConst (k : ℕ+) (m : ℕ) : ℚ :=
  -(if m = 0 then bernoulli (k : ℕ) / (2 * ((k : ℕ).factorial : ℚ)) else 0) -
    (if (k : ℕ) = 1 then bernoulli (m + 1) / (2 * ((m + 1 : ℕ) : ℚ)) else 0)

lemma cmesDepthOneConst_def (k : ℕ+) (m : ℕ) :
    cmesDepthOneConst k m =
      -(if m = 0 then bernoulli (k : ℕ) / (2 * ((k : ℕ).factorial : ℚ)) else 0) -
        (if (k : ℕ) = 1 then bernoulli (m + 1) / (2 * ((m + 1 : ℕ) : ℚ)) else 0) := rfl

/-- Explicit depth-1 combinatorial bi-multiple Eisenstein series $G\binom{k}{m} \in
\mathbb{Q}\llbracket q\rrbracket$:
$$G\binom{k}{m} = -\delta_{m, 0}\frac{B_k}{2 \cdot k!} - \delta_{k, 1}\frac{B_{m+1}}{2(m+1)} +
\frac{1}{(k - 1)!} \sum_{u, v \ge 1} u^m v^{k - 1} q^{uv}.$$ -/
noncomputable def cmesDepthOne (k : ℕ+) (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (cmesDepthOneConst k m) + biBracket [(k, m)]

lemma cmesDepthOne_def (k : ℕ+) (m : ℕ) :
    cmesDepthOne k m = PowerSeries.C (cmesDepthOneConst k m) + biBracket [(k, m)] := rfl

@[simp] lemma constantCoeff_cmesDepthOne (k : ℕ+) (m : ℕ) :
    PowerSeries.constantCoeff (cmesDepthOne k m) = cmesDepthOneConst k m := by
  rw [← coeff_zero_eq_constantCoeff_apply, cmesDepthOne, map_add, coeff_zero_C,
    coeff_zero_biBracket_cons, add_zero]

lemma coeff_zero_cmesDepthOne (k : ℕ+) (m : ℕ) :
    PowerSeries.coeff 0 (cmesDepthOne k m) = cmesDepthOneConst k m := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_cmesDepthOne]

/-- Every depth-1 combinatorial bi-multiple Eisenstein series belongs to `biBracketSpan`. -/
theorem cmesDepthOne_mem_biBracketSpan (k : ℕ+) (m : ℕ) : cmesDepthOne k m ∈ biBracketSpan := by
  refine Submodule.add_mem _ ?_ (biBracket_mem_biBracketSpan [(k, m)])
  rw [show PowerSeries.C (cmesDepthOneConst k m) = cmesDepthOneConst k m • biBracket [] by
    rw [biBracket_nil, Algebra.smul_def, mul_one]; rfl]
  exact Submodule.smul_mem _ _ (biBracket_mem_biBracketSpan [])

/-- Prefix-sum polynomial $\sum_{j \le \mathrm{Fin.rev}\, i} X_j \in
\mathbb{Q}[X_0, \dots, X_{d-1}]$ appearing in the first row of the swap-invariance
transformation. -/
noncomputable def cmesAccumMvPoly (d : ℕ) (i : Fin d) : MvPolynomial (Fin d) ℚ :=
  ∑ j ∈ Finset.Iic i.rev, MvPolynomial.X j

/-- Step-difference polynomial $X_{d - 1 - i} - X_{d - i} \in \mathbb{Q}[X_0, \dots, X_{d-1}]$
(with $X_d = 0$) appearing in the second row of the swap-invariance transformation. -/
noncomputable def cmesDiffMvPoly (d : ℕ) (i : Fin d) : MvPolynomial (Fin d) ℚ :=
  if h : i.rev.1 + 1 < d then MvPolynomial.X i.rev - MvPolynomial.X ⟨i.rev.1 + 1, h⟩
  else MvPolynomial.X i.rev

/-- Finite set of all tuples $t : \mathrm{Fin}\, d \to \mathbb{N}$ whose entries sum to $S$. -/
def cmesTupleSumFinset (d S : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.univ.image fun (f : Fin d → Fin (S + 1)) (i : Fin d) ↦ (f i).1).filter
    fun t ↦ ∑ i : Fin d, t i = S

@[simp] lemma mem_cmesTupleSumFinset (d S : ℕ) (t : Fin d → ℕ) :
    t ∈ cmesTupleSumFinset d S ↔ ∑ i : Fin d, t i = S := by
  simp only [cmesTupleSumFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hsum
  exact ⟨fun i ↦ ⟨t i, Nat.lt_succ_of_le (hsum ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))⟩, rfl⟩

@[simp] lemma cmesTupleSumFinset_zero (d : ℕ) : cmesTupleSumFinset d 0 = {fun _ ↦ 0} := by
  ext t; simp [funext_iff]

@[simp] lemma cmesTupleSumFinset_one (S : ℕ) : cmesTupleSumFinset 1 S = {fun _ ↦ S} := by
  ext t; simp [funext_iff, Fin.forall_fin_one]

/-- Product polynomial $\prod_{i=1}^d (Y_1 + \dots + Y_{d + 1 - i})^{a'_i} \in
\mathbb{Q}[Y_0, \dots, Y_{d-1}]$ appearing in the swap-invariance generating series. -/
noncomputable def cmesAccumProdMvPoly (d : ℕ) (a' : Fin d → ℕ) : MvPolynomial (Fin d) ℚ :=
  ∏ i : Fin d, cmesAccumMvPoly d i ^ a' i

/-- Product polynomial $\prod_{i=1}^d \frac{1}{(b'_i)!} (X_{d + 1 - i} - X_{d + 2 - i})^{b'_i} \in
\mathbb{Q}[X_0, \dots, X_{d-1}]$ appearing in the swap-invariance generating series. -/
noncomputable def cmesDiffProdMvPoly (d : ℕ) (b' : Fin d → ℕ) : MvPolynomial (Fin d) ℚ :=
  ∏ i : Fin d, ((b' i).factorial : ℚ)⁻¹ • (cmesDiffMvPoly d i ^ b' i)

@[simp] lemma cmesDiffProdMvPoly_zero (d : ℕ) : cmesDiffProdMvPoly d (fun _ ↦ 0) = 1 := by
  simp [cmesDiffProdMvPoly]

/-- Bi-index word $[(a_1 + 1, b_1), \dots, (a_d + 1, b_d)]$ associated to exponent tuples
`a b : Fin d → ℕ`. -/
def cmesWordOfTuples (d : ℕ) (a b : Fin d → ℕ) : List (ℕ+ × ℕ) :=
  List.ofFn fun i : Fin d ↦ (Nat.toPNat' (a i + 1), b i)

@[simp] lemma cmesWordOfTuples_one (a b : Fin 1 → ℕ) :
    cmesWordOfTuples 1 a b = [(Nat.toPNat' (a 0 + 1), b 0)] := rfl

@[simp] lemma cmesWordOfTuples_two (a b : Fin 2 → ℕ) :
    cmesWordOfTuples 2 a b = [(Nat.toPNat' (a 0 + 1), b 0), (Nat.toPNat' (a 1 + 1), b 1)] := rfl

/-- Coefficient of $\prod_{i=1}^d X_i^{a_i} Y_i^{b_i}$ in
$\mathfrak{G}\binom{X_1, \dots, X_d}{Y_1, \dots, Y_d}$:
$$\left(\prod_{i=1}^d \frac{1}{b_i!}\right) G\binom{a_1 + 1, \dots, a_d + 1}{b_1, \dots, b_d}.$$ -/
noncomputable def cmesGenCoeff (G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ)
    (d : ℕ) (a b : Fin d → ℕ) : PowerSeries ℚ :=
  (∏ i : Fin d, ((b i).factorial : ℚ)⁻¹) • G (ofBiWord (cmesWordOfTuples d a b))

lemma cmesGenCoeff_def (G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ)
    (d : ℕ) (a b : Fin d → ℕ) :
    cmesGenCoeff G d a b =
      (∏ i : Fin d, ((b i).factorial : ℚ)⁻¹) • G (ofBiWord (cmesWordOfTuples d a b)) := rfl

/-- Coefficient of $\prod_{i=1}^d X_i^{a_i} Y_i^{b_i}$ in the swap-transformed generating series
$$\mathfrak{G}\binom{Y_1 + \dots + Y_d, \dots, Y_1 + Y_2, Y_1}
{X_d, X_{d-1} - X_d, \dots, X_1 - X_2}.$$ -/
noncomputable def cmesSwapGenCoeff (G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ)
    (d : ℕ) (a b : Fin d → ℕ) : PowerSeries ℚ :=
  ∑ a' ∈ cmesTupleSumFinset d (∑ i : Fin d, b i),
    ∑ b' ∈ cmesTupleSumFinset d (∑ i : Fin d, a i),
      (MvPolynomial.lcoeff ℚ (Finsupp.equivFunOnFinite.symm b) (cmesAccumProdMvPoly d a') *
        MvPolynomial.lcoeff ℚ (Finsupp.equivFunOnFinite.symm a) (cmesDiffProdMvPoly d b')) •
        G (ofBiWord (cmesWordOfTuples d a' b'))

lemma cmesSwapGenCoeff_def (G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ)
    (d : ℕ) (a b : Fin d → ℕ) :
    cmesSwapGenCoeff G d a b =
      ∑ a' ∈ cmesTupleSumFinset d (∑ i : Fin d, b i),
        ∑ b' ∈ cmesTupleSumFinset d (∑ i : Fin d, a i),
          (MvPolynomial.lcoeff ℚ (Finsupp.equivFunOnFinite.symm b) (cmesAccumProdMvPoly d a') *
            MvPolynomial.lcoeff ℚ (Finsupp.equivFunOnFinite.symm a) (cmesDiffProdMvPoly d b')) •
            G (ofBiWord (cmesWordOfTuples d a' b')) := rfl

/-- Predicate characterizing a Bachmann–Burmester combinatorial bi-multiple Eisenstein series
morphism $G : (\mathbb{Q}\langle\mathcal{Y}^{\mathrm{bi}}\rangle, *) \toₐ[\mathbb{Q}]
\mathbb{Q}\llbracket q\rrbracket$:
1. its range as a $\mathbb{Q}$-subspace equals `biBracketSpan`,
2. on depth-$1$ words it agrees with `cmesDepthOne`,
3. its generating series are swap-invariant for all $d \ge 1$,
4. on every non-empty bi-word $u$, $G(u) - g(u) \in
   \mathrm{biBracketWeightFiltration}(\mathrm{wt}(u) - 1)$,
5. on every non-empty positive word $w$, $G(w, 0) - g(w) \in
   \mathrm{bracketWeightFiltration}(\mathrm{wt}(w) - 1)$. -/
def IsCombinatorialMESMorphism (G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ) : Prop :=
  G.range.toSubmodule = biBracketSpan ∧
  (∀ (k : ℕ+) (m : ℕ), G (ofBiWord [(k, m)]) = cmesDepthOne k m) ∧
  (∀ (d : ℕ), 1 ≤ d → ∀ (a b : Fin d → ℕ), cmesGenCoeff G d a b = cmesSwapGenCoeff G d a b) ∧
  (∀ u : List (ℕ+ × ℕ), u ≠ [] →
    G (ofBiWord u) - biBracket u ∈ biBracketWeightFiltration (biWordWeight u - 1)) ∧
  (∀ w : List ℕ+, w ≠ [] →
    G (ofBiWord (w.map (·, 0))) - bracket w ∈ bracketWeightFiltration (posWordWeight w - 1))

lemma isCombinatorialMESMorphism_iff (G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ) :
    IsCombinatorialMESMorphism G ↔
      G.range.toSubmodule = biBracketSpan ∧
      (∀ (k : ℕ+) (m : ℕ), G (ofBiWord [(k, m)]) = cmesDepthOne k m) ∧
      (∀ (d : ℕ), 1 ≤ d → ∀ (a b : Fin d → ℕ), cmesGenCoeff G d a b = cmesSwapGenCoeff G d a b) ∧
      (∀ u : List (ℕ+ × ℕ), u ≠ [] →
        G (ofBiWord u) - biBracket u ∈ biBracketWeightFiltration (biWordWeight u - 1)) ∧
      (∀ w : List ℕ+, w ≠ [] →
        G (ofBiWord (w.map (·, 0))) - bracket w ∈ bracketWeightFiltration (posWordWeight w - 1)) :=
  Iff.rfl

/-- Triangular spanning theorem: if an algebra morphism
$G : \mathrm{BiStuffleAlgebra} \toₐ[\mathbb{Q}] \mathbb{Q}\llbracket q\rrbracket$ satisfies the
leading bracket congruence $G(w, 0) - g(w) \in \mathrm{bracketWeightFiltration}(\mathrm{wt}(w) - 1)$
for every non-empty word $w \in \mathbb{N}_+^*$, then the $\mathbb{Q}$-linear span of
$\{G(w, 0) \mid w \in \mathbb{N}_+^*\}$ equals `bracketSpan`. -/
theorem span_range_map_zero_eq_bracketSpan_of_leading
    {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hlead : ∀ w : List ℕ+, w ≠ [] →
      G (ofBiWord (w.map (·, 0))) - bracket w ∈ bracketWeightFiltration (posWordWeight w - 1)) :
    Submodule.span ℚ (Set.range fun w : List ℕ+ ↦ G (ofBiWord (w.map (·, 0)))) = bracketSpan := by
  set S := Submodule.span ℚ (Set.range fun w : List ℕ+ ↦ G (ofBiWord (w.map (·, 0))))
  have hle : S ≤ bracketSpan := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    refine SetLike.mem_coe.mpr ?_
    rcases w with _ | ⟨k, tl⟩
    · simp only [List.map_nil, ofBiWord_nil, map_one, ← bracket_nil]
      exact bracket_mem_bracketSpan []
    · have hdiff :=
        bracketWeightFiltration_le_bracketSpan _ (hlead (k :: tl) (List.cons_ne_nil k tl))
      have hbr := bracket_mem_bracketSpan (k :: tl)
      simpa only [sub_add_cancel] using Submodule.add_mem bracketSpan hdiff hbr
  have hfilt : ∀ n : ℕ, bracketWeightFiltration n ≤ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hwn, rfl⟩
      refine SetLike.mem_coe.mpr ?_
      rcases w with _ | ⟨k, tl⟩
      · have h1 : (1 : PowerSeries ℚ) ∈ S := by
          have : G (ofBiWord (([] : List ℕ+).map (·, 0))) ∈ S := Submodule.subset_span ⟨[], rfl⟩
          simpa only [List.map_nil, ofBiWord_nil, map_one] using this
        simpa only [bracket_nil] using h1
      · have hGmem : G (ofBiWord ((k :: tl).map (·, 0))) ∈ S :=
          Submodule.subset_span ⟨k :: tl, rfl⟩
        have hpos : 0 < posWordWeight (k :: tl) := by
          rw [posWordWeight_cons]; have := k.pos; omega
        have hlt : posWordWeight (k :: tl) - 1 < n := by omega
        have hdiff : G (ofBiWord ((k :: tl).map (·, 0))) - bracket (k :: tl) ∈ S :=
          ih (posWordWeight (k :: tl) - 1) hlt (hlead (k :: tl) (List.cons_ne_nil k tl))
        simpa only [sub_sub_cancel] using Submodule.sub_mem S hGmem hdiff
  refine le_antisymm hle (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, rfl⟩
  exact hfilt (posWordWeight w) (bracket_mem_bracketWeightFiltration le_rfl)

end CombinatorialMESDefs

end MultipleZeta
