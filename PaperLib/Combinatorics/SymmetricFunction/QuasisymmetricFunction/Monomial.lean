module

public import PaperLib.Combinatorics.SymmetricFunction.QuasisymmetricFunction.Basic
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Monomial Basis and Homogeneous Grading of Quasisymmetric Functions

This module develops the monomial basis $\{M_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$
and the homogeneous $\mathbb{N}$-grading of the $R$-algebra
`PaperLib.MvPowerSeries.quasisymmetricSubalgebra R` of quasisymmetric formal power series over a
commutative semiring $R$.

## Main definitions

- `PaperLib.MvPowerSeries.compOfFinsupp`: the strong composition formed by the positive values of
  a finitely supported exponent vector $m : \mathbb{N}_+ \to_0 \mathbb{N}$ read in increasing
  order of its support.
- `PaperLib.MvPowerSeries.canonicalMonomialExp`: the canonical exponent vector placing the entries
  of a composition $\alpha$ on the initial variables $1, \dots, |\alpha|$.
- `PaperLib.MvPowerSeries.monomialQSymSeries`: the monomial quasisymmetric formal power series
  $M_\alpha = \sum_{i_1 < \dots < i_k} X_{i_1}^{\alpha_1} \cdots X_{i_k}^{\alpha_k}$.
- `PaperLib.MvPowerSeries.monomialQSym`: $M_\alpha$ viewed as an element of
  `PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`.
- `PaperLib.MvPowerSeries.qsymCoeffM`: the $R$-linear functional extracting the coefficient of
  $M_\alpha$.
- `PaperLib.MvPowerSeries.qsymLinearEquivNSymQSym`: the $R$-linear isomorphism
  `PaperLib.MvPowerSeries.quasisymmetricSubalgebra R ≃ₗ[R] NSym.QSym R` sending $M_\alpha$ to
  `NSym.monomialQSym α`.
- `PaperLib.MvPowerSeries.monomialQSymBasis`: the free $R$-module basis $\{M_\alpha\}$ of
  `PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`.
- `PaperLib.MvPowerSeries.qsymHomogeneous` and
  `PaperLib.MvPowerSeries.instGradedAlgebraQsymHomogeneous`: the homogeneous degree-$n$ submodules
  and the resulting `GradedAlgebra` structure on
  `PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`.

## Implementation notes

All proofs in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

/-! ### Compositions of finitely supported exponent vectors -/

section CompositionOfFinsupp

/-- The strong composition of a finitely supported exponent vector `m : ℕ+ →₀ ℕ`, obtained by
listing its nonzero values `m i` as `i` traverses `m.support` in strictly increasing order. -/
def compOfFinsupp (m : ℕ+ →₀ ℕ) : List ℕ+ :=
  List.ofFn fun k : Fin m.support.card ↦
    Nat.toPNat (m (m.support.orderEmbOfFin rfl k))
      (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (Finset.orderEmbOfFin_mem m.support rfl k)))

/-- Definitional expansion of `PaperLib.MvPowerSeries.compOfFinsupp`. -/
theorem compOfFinsupp_def (m : ℕ+ →₀ ℕ) :
    compOfFinsupp m = List.ofFn fun k : Fin m.support.card ↦
      Nat.toPNat (m (m.support.orderEmbOfFin rfl k))
        (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp (Finset.orderEmbOfFin_mem m.support rfl k))) := by
  rfl

/-- The length of `compOfFinsupp m` equals the cardinality of `m.support`. -/
@[simp] theorem length_compOfFinsupp (m : ℕ+ →₀ ℕ) :
    (compOfFinsupp m).length = m.support.card := by
  rw [compOfFinsupp_def, List.length_ofFn]

/-- The composition of the zero exponent vector is the empty composition `[]`. -/
@[simp] theorem compOfFinsupp_zero : compOfFinsupp 0 = [] := by
  rw [List.eq_nil_iff_length_eq_zero, length_compOfFinsupp, Finsupp.support_zero, Finset.card_empty]

/-- The weight of `compOfFinsupp m` equals the total degree `m.degree`. -/
@[simp] theorem compWeight_compOfFinsupp (m : ℕ+ →₀ ℕ) :
    NSym.compWeight (compOfFinsupp m) = m.degree := by
  rw [NSym.compWeight_def, compOfFinsupp_def, List.map_ofFn, List.sum_ofFn]
  change (∑ k : Fin m.support.card, m (m.support.orderEmbOfFin rfl k)) = m.sum (fun _ v ↦ v)
  rw [Finsupp.sum]
  refine Finset.sum_bij (fun (k : Fin m.support.card) _ ↦ m.support.orderEmbOfFin rfl k) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.orderEmbOfFin_mem m.support rfl k
  · intro k₁ _ k₂ _ h; exact (m.support.orderEmbOfFin rfl).injective h
  · intro s hs
    obtain ⟨k, hk⟩ := (m.support.orderIsoOfFin rfl).surjective ⟨s, hs⟩
    exact ⟨k, Finset.mem_univ k, congrArg Subtype.val hk⟩
  · intro k _; rfl

/-- Auxiliary helper: the exponent vector with positive exponents `α` placed at strictly increasing
indices `i : Fin α.length ↪o ℕ+`. -/
private noncomputable def expOfEmb (α : List ℕ+) (i : Fin α.length ↪o ℕ+) : ℕ+ →₀ ℕ :=
  ∑ k : Fin α.length, Finsupp.single (i k) (α.get k : ℕ)

private theorem expOfEmb_apply_at (α : List ℕ+) (i : Fin α.length ↪o ℕ+) (k : Fin α.length) :
    expOfEmb α i (i k) = (α.get k : ℕ) := by
  simp only [expOfEmb, Finset.sum_apply', Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : i j ≠ i k := fun h ↦ hjk (i.injective h)
    simp [hne]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem support_expOfEmb (α : List ℕ+) (i : Fin α.length ↪o ℕ+) :
    (expOfEmb α i).support = Finset.univ.map i.toEmbedding := by
  ext x
  simp only [Finsupp.mem_support_iff, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · intro hx
    by_contra hnot
    apply hx
    simp only [expOfEmb, Finset.sum_apply', Finsupp.single_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i k ≠ x := fun h ↦ hnot ⟨k, h⟩
    simp [hne]
  · rintro ⟨k, rfl⟩
    rw [expOfEmb_apply_at]
    exact (α.get k).ne_zero

private theorem card_support_expOfEmb (α : List ℕ+) (i : Fin α.length ↪o ℕ+) :
    (expOfEmb α i).support.card = α.length := by
  rw [support_expOfEmb, Finset.card_map, Finset.card_fin]

private theorem orderEmbOfFin_expOfEmb (α : List ℕ+) (i : Fin α.length ↪o ℕ+) :
    (expOfEmb α i).support.orderEmbOfFin (card_support_expOfEmb α i) = i := by
  refine (Finset.orderEmbOfFin_unique' (card_support_expOfEmb α i) ?_).symm
  intro k
  rw [support_expOfEmb, Finset.mem_map]
  exact ⟨k, Finset.mem_univ k, rfl⟩

private theorem compOfFinsupp_expOfEmb (α : List ℕ+) (i : Fin α.length ↪o ℕ+) :
    compOfFinsupp (expOfEmb α i) = α := by
  refine List.ext_getElem ?_ ?_
  · rw [length_compOfFinsupp, card_support_expOfEmb]
  · intro n hn₁ hn₂
    simp only [compOfFinsupp_def, List.getElem_ofFn]
    apply PNat.eq
    change expOfEmb α i ((expOfEmb α i).support.orderEmbOfFin rfl _) = (α[n]'hn₂ : ℕ)
    have hcard : (expOfEmb α i).support.card = α.length := card_support_expOfEmb α i
    have hemb : (expOfEmb α i).support.orderEmbOfFin rfl ⟨n, by rwa [← length_compOfFinsupp]⟩ =
        i ⟨n, hn₂⟩ := by
      have h1 := congrArg (fun e : Fin α.length ↪o ℕ+ ↦ e ⟨n, hn₂⟩)
        (orderEmbOfFin_expOfEmb α i)
      refine Eq.trans ?_ h1
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [hemb, expOfEmb_apply_at]
    rfl

private theorem eq_expOfEmb_of_compOfFinsupp_eq {m : ℕ+ →₀ ℕ} {α : List ℕ+}
    (h : compOfFinsupp m = α) :
    m = expOfEmb α (m.support.orderEmbOfFin (by rw [← length_compOfFinsupp, h])) := by
  subst h
  have hcard : m.support.card = (compOfFinsupp m).length := (length_compOfFinsupp m).symm
  let i : Fin (compOfFinsupp m).length ↪o ℕ+ := m.support.orderEmbOfFin hcard
  have hval : ∀ k : Fin (compOfFinsupp m).length, m (i k) = ((compOfFinsupp m).get k : ℕ) := by
    intro k
    simp only [compOfFinsupp_def, List.get_eq_getElem, List.getElem_ofFn]
    change m (i k) = m (m.support.orderEmbOfFin rfl ⟨k.1, by
      rw [← length_compOfFinsupp]; exact k.2⟩)
    congr 1
  conv_lhs => rw [← Finsupp.sum_single m]
  rw [expOfEmb]
  refine (Finset.sum_bij (fun (k : Fin (compOfFinsupp m).length) _ ↦ i k) ?_ ?_ ?_ ?_).symm
  · intro k _; exact Finset.orderEmbOfFin_mem m.support hcard k
  · intro k₁ _ k₂ _ heq; exact i.injective heq
  · intro s hs
    obtain ⟨k, hk⟩ := (m.support.orderIsoOfFin hcard).surjective ⟨s, hs⟩
    exact ⟨k, Finset.mem_univ k, congrArg Subtype.val hk⟩
  · intro k _; rw [hval k]

private theorem expOfEmb_injective (α : List ℕ+) :
    Function.Injective (expOfEmb α) := by
  intro i₁ i₂ h
  have hsupp : (expOfEmb α i₁).support = (expOfEmb α i₂).support := congrArg Finsupp.support h
  have hmem : ∀ k : Fin α.length, i₁ k ∈ (expOfEmb α i₂).support := fun k ↦ by
    rw [← hsupp, support_expOfEmb, Finset.mem_map]
    exact ⟨k, Finset.mem_univ k, rfl⟩
  exact (Finset.orderEmbOfFin_unique' (card_support_expOfEmb α i₂) hmem).trans
    (orderEmbOfFin_expOfEmb α i₂)

/-- The composition of a single positive exponent `Finsupp.single i a` is the singleton `[a]`. -/
@[simp] theorem compOfFinsupp_single (i a : ℕ+) :
    compOfFinsupp (Finsupp.single i (a : ℕ)) = [a] := by
  let emb : Fin ([a] : List ℕ+).length ↪o ℕ+ :=
    OrderEmbedding.ofStrictMono (fun _ ↦ i) fun x y hxy ↦ by
      have hx := x.2
      have hy := y.2
      simp only [List.length_singleton] at hx hy
      omega
  have heq : Finsupp.single i (a : ℕ) = expOfEmb [a] emb := by
    simp [expOfEmb, emb]
  rw [heq]
  exact compOfFinsupp_expOfEmb [a] emb

/-- Strictly order-preserving variable shifts preserve `compOfFinsupp`. -/
@[simp] theorem compOfFinsupp_embDomain (φ : ℕ+ ↪o ℕ+) (m : ℕ+ →₀ ℕ) :
    compOfFinsupp (m.embDomain φ.toEmbedding) = compOfFinsupp m := by
  let α := compOfFinsupp m
  have hm : m = expOfEmb α (m.support.orderEmbOfFin (by rw [length_compOfFinsupp])) :=
    eq_expOfEmb_of_compOfFinsupp_eq rfl
  let i : Fin α.length ↪o ℕ+ := m.support.orderEmbOfFin (by rw [length_compOfFinsupp])
  have hφ : m.embDomain φ.toEmbedding = expOfEmb α (i.trans φ) := by
    conv_lhs => rw [hm]
    simp only [expOfEmb, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single, RelEmbedding.coe_toEmbedding]
    rfl
  rw [hφ]
  exact compOfFinsupp_expOfEmb α (i.trans φ)

/-- Auxiliary strictly increasing embedding sending `k : Fin n` to `k.1.succPNat : ℕ+`. -/
private def canonicalIndexEmb (n : ℕ) : Fin n ↪o ℕ+ :=
  OrderEmbedding.ofStrictMono (fun k : Fin n ↦ k.1.succPNat)
    (fun _ _ h ↦ Nat.succ_lt_succ h)

/-- The canonical exponent vector placing the entries of a strong composition `α` on the initial
variables `1, 2, ..., α.length`. -/
noncomputable def canonicalMonomialExp (α : List ℕ+) : ℕ+ →₀ ℕ :=
  ∑ k : Fin α.length, Finsupp.single k.1.succPNat (α.get k : ℕ)

/-- Definitional expansion of `PaperLib.MvPowerSeries.canonicalMonomialExp`. -/
theorem canonicalMonomialExp_def (α : List ℕ+) :
    canonicalMonomialExp α =
      ∑ k : Fin α.length, Finsupp.single k.1.succPNat (α.get k : ℕ) := by
  rfl

private theorem canonicalMonomialExp_eq_expOfEmb (α : List ℕ+) :
    canonicalMonomialExp α = expOfEmb α (canonicalIndexEmb α.length) := rfl

/-- The canonical exponent vector of the empty composition is `0`. -/
@[simp] theorem canonicalMonomialExp_nil : canonicalMonomialExp [] = 0 := by
  rw [canonicalMonomialExp_def]
  simp

/-- The canonical exponent vector of a singleton composition `[a]` is `Finsupp.single 1 a`. -/
@[simp] theorem canonicalMonomialExp_singleton (a : ℕ+) :
    canonicalMonomialExp [a] = Finsupp.single 1 (a : ℕ) := by
  rw [canonicalMonomialExp_def]
  simp
  rfl

/-- Extracting the composition of `canonicalMonomialExp α` recovers `α`. -/
@[simp] theorem compOfFinsupp_canonicalMonomialExp (α : List ℕ+) :
    compOfFinsupp (canonicalMonomialExp α) = α := by
  rw [canonicalMonomialExp_eq_expOfEmb]
  exact compOfFinsupp_expOfEmb α (canonicalIndexEmb α.length)

/-- The degree of `canonicalMonomialExp α` equals the weight `NSym.compWeight α`. -/
@[simp] theorem degree_canonicalMonomialExp (α : List ℕ+) :
    (canonicalMonomialExp α).degree = NSym.compWeight α := by
  rw [← compWeight_compOfFinsupp, compOfFinsupp_canonicalMonomialExp]

/-- Extension of a finite strictly increasing embedding `Fin k ↪o ℕ+` to `ℕ+ ↪o ℕ+`. -/
private def extendIndexEmb {k : ℕ} (i : Fin k ↪o ℕ+) : ℕ+ ↪o ℕ+ :=
  let maxVal : ℕ+ := match k with
    | 0 => 1
    | m + 1 => i ⟨m, by omega⟩
  let g : ℕ+ → ℕ+ := fun t ↦
    if ht : (t : ℕ) ≤ k then i ⟨(t : ℕ) - 1, by have := t.pos; omega⟩
    else Nat.toPNat ((maxVal : ℕ) + ((t : ℕ) - k)) (by have := maxVal.pos; omega)
  OrderEmbedding.ofStrictMono g (fun a b hab ↦ by
    have ha_pos : 0 < (a : ℕ) := a.pos
    have hb_pos : 0 < (b : ℕ) := b.pos
    have hlt : (a : ℕ) < (b : ℕ) := hab
    by_cases ha : (a : ℕ) ≤ k <;> by_cases hb : (b : ℕ) ≤ k
    · have hga : g a = i ⟨(a : ℕ) - 1, by omega⟩ := dite_eq_left ha
      have hgb : g b = i ⟨(b : ℕ) - 1, by omega⟩ := dite_eq_left hb
      rw [hga, hgb]
      exact i.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · have hk_pos : 0 < k := Nat.lt_of_lt_of_le ha_pos ha
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
      have hga : g a = i ⟨(a : ℕ) - 1, by omega⟩ := dite_eq_left ha
      have hgb : g b = Nat.toPNat ((maxVal : ℕ) + ((b : ℕ) - (m + 1))) (by
          have := maxVal.pos; omega) := dite_eq_right hb
      rw [hga, hgb]
      have hle : i ⟨(a : ℕ) - 1, by omega⟩ ≤ i ⟨m, by omega⟩ :=
        i.monotone (Fin.mk_le_mk.mpr (by omega))
      have hle' : (i ⟨(a : ℕ) - 1, by omega⟩ : ℕ) ≤ (maxVal : ℕ) := by
        simpa [maxVal] using hle
      change (i ⟨(a : ℕ) - 1, by omega⟩ : ℕ) < (maxVal : ℕ) + ((b : ℕ) - (m + 1))
      omega
    · exfalso; omega
    · have hga : g a = Nat.toPNat ((maxVal : ℕ) + ((a : ℕ) - k)) (by have := maxVal.pos; omega) :=
        dite_eq_right ha
      have hgb : g b = Nat.toPNat ((maxVal : ℕ) + ((b : ℕ) - k)) (by have := maxVal.pos; omega) :=
        dite_eq_right hb
      rw [hga, hgb]
      change (maxVal : ℕ) + ((a : ℕ) - k) < (maxVal : ℕ) + ((b : ℕ) - k)
      omega)

private theorem extendIndexEmb_apply {k : ℕ} (i : Fin k ↪o ℕ+) (r : Fin k) :
    extendIndexEmb i r.1.succPNat = i r := by
  have hval : (r.1.succPNat : ℕ) = r.1 + 1 := rfl
  have hle : (r.1.succPNat : ℕ) ≤ k := by have := r.2; omega
  have happ : extendIndexEmb i r.1.succPNat =
      i ⟨(r.1.succPNat : ℕ) - 1, by have := r.2; omega⟩ := dite_eq_left hle
  rw [happ]
  congr 1

private theorem embDomain_extendIndexEmb_canonicalMonomialExp (α : List ℕ+)
    (i : Fin α.length ↪o ℕ+) :
    (canonicalMonomialExp α).embDomain (extendIndexEmb i).toEmbedding = expOfEmb α i := by
  simp only [canonicalMonomialExp_def, expOfEmb, Finsupp.embDomain_eq_mapDomain,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, RelEmbedding.coe_toEmbedding]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [extendIndexEmb_apply]

/-- A quasisymmetric power series has equal coefficients on any two exponent vectors sharing the
same underlying composition `compOfFinsupp`. -/
theorem IsQuasisymmetric.coeff_eq_of_compOfFinsupp_eq {R : Type*} [Semiring R]
    {f : MvPowerSeries ℕ+ R} (hf : IsQuasisymmetric f) {m₁ m₂ : ℕ+ →₀ ℕ}
    (h : compOfFinsupp m₁ = compOfFinsupp m₂) : coeff m₁ f = coeff m₂ f := by
  obtain ⟨_, hinv⟩ := (isQuasisymmetric_def f).mp hf
  let α := compOfFinsupp m₁
  have hm₁ : m₁ = expOfEmb α (m₁.support.orderEmbOfFin (by rw [length_compOfFinsupp])) :=
    eq_expOfEmb_of_compOfFinsupp_eq rfl
  have hm₂ : m₂ = expOfEmb α (m₂.support.orderEmbOfFin (by rw [← length_compOfFinsupp, ← h])) :=
    eq_expOfEmb_of_compOfFinsupp_eq h.symm
  rw [hm₁, hm₂, ← embDomain_extendIndexEmb_canonicalMonomialExp,
    ← embDomain_extendIndexEmb_canonicalMonomialExp, hinv, hinv]

/-- Characterization of quasisymmetry via `compOfFinsupp`: `f` is quasisymmetric if and only if
it has bounded degree and every monomial coefficient depends only on `compOfFinsupp m`, agreeing
with the coefficient at `canonicalMonomialExp (compOfFinsupp m)`. -/
theorem isQuasisymmetric_iff_compOfFinsupp {R : Type*} [Semiring R] {f : MvPowerSeries ℕ+ R} :
    IsQuasisymmetric f ↔
      HasBoundedDegree f ∧
        ∀ m : ℕ+ →₀ ℕ, coeff m f = coeff (canonicalMonomialExp (compOfFinsupp m)) f := by
  constructor
  · intro hf
    refine ⟨((isQuasisymmetric_def f).mp hf).1, fun m ↦ ?_⟩
    exact hf.coeff_eq_of_compOfFinsupp_eq (compOfFinsupp_canonicalMonomialExp _).symm
  · rintro ⟨hbdd, hcomp⟩
    rw [isQuasisymmetric_def]
    refine ⟨hbdd, fun φ m ↦ ?_⟩
    rw [hcomp (m.embDomain φ.toEmbedding), compOfFinsupp_embDomain, ← hcomp m]

end CompositionOfFinsupp

/-! ### Monomial quasisymmetric power series $M_\alpha$ -/

section MonomialSeries

private theorem prod_X_pow_eq_monomial (R : Type*) [CommSemiring R] (α : List ℕ+)
    (i : Fin α.length ↪o ℕ+) :
    (∏ k : Fin α.length, (X (i k) : MvPowerSeries ℕ+ R) ^ (α.get k : ℕ)) =
      monomial (expOfEmb α i) (1 : R) := by
  have hpow : ∀ k : Fin α.length,
      (X (i k) : MvPowerSeries ℕ+ R) ^ (α.get k : ℕ) =
        monomial (Finsupp.single (i k) (α.get k : ℕ)) (1 : R) := fun k ↦ by
    rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp_rw [hpow]
  rw [expOfEmb]
  induction (Finset.univ : Finset (Fin α.length)) using Finset.cons_induction with
  | empty => simp [monomial_zero_eq_C_apply]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, monomial_mul_monomial, one_mul]

/-- The monomial quasisymmetric formal power series $M_\alpha \in R[\![X_1, X_2, \dots]\!]$
indexed by a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$, defined as the locally
finite sum $\sum_{i_1 < \dots < i_k} X_{i_1}^{\alpha_1} \cdots X_{i_k}^{\alpha_k}$. -/
noncomputable def monomialQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    MvPowerSeries ℕ+ R :=
  lsum fun i : Fin α.length ↪o ℕ+ ↦
    ∏ k : Fin α.length, (X (i k) : MvPowerSeries ℕ+ R) ^ (α.get k : ℕ)

/-- Definitional expansion of `PaperLib.MvPowerSeries.monomialQSymSeries`. -/
theorem monomialQSymSeries_def (R : Type*) [CommSemiring R] (α : List ℕ+) :
    monomialQSymSeries R α =
      lsum fun i : Fin α.length ↪o ℕ+ ↦
        ∏ k : Fin α.length, (X (i k) : MvPowerSeries ℕ+ R) ^ (α.get k : ℕ) := by
  rfl

/-- Equivalent presentation of `monomialQSymSeries` as a locally finite sum of monomials
`monomial (∑ k, Finsupp.single (i k) (α.get k)) 1`. -/
theorem monomialQSymSeries_eq_lsum_monomial (R : Type*) [CommSemiring R] (α : List ℕ+) :
    monomialQSymSeries R α =
      lsum fun i : Fin α.length ↪o ℕ+ ↦
        monomial (∑ k : Fin α.length, Finsupp.single (i k) (α.get k : ℕ)) (1 : R) := by
  rw [monomialQSymSeries_def]
  congr 1
  funext i
  exact prod_X_pow_eq_monomial R α i

/-- The monomial family defining `monomialQSymSeries R α` is locally finite (`SummableFamily`). -/
theorem summableFamily_monomialQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    SummableFamily
      (fun i : Fin α.length ↪o ℕ+ ↦
        ∏ k : Fin α.length, (X (i k) : MvPowerSeries ℕ+ R) ^ (α.get k : ℕ)) := by
  rw [summableFamily_def]
  intro m
  have hsub : { i : Fin α.length ↪o ℕ+ |
      (∏ k : Fin α.length, (X (i k) : MvPowerSeries ℕ+ R) ^ (α.get k : ℕ)) m ≠ 0 } ⊆
      { i : Fin α.length ↪o ℕ+ | expOfEmb α i = m } := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [prod_X_pow_eq_monomial] at hi
    by_contra hne
    apply hi
    change coeff m (monomial (expOfEmb α i) (1 : R)) = 0
    rw [coeff_monomial, ite_eq_right (Ne.symm hne)]
  refine Set.Finite.subset ?_ hsub
  exact Set.Subsingleton.finite fun i₁ h₁ i₂ h₂ ↦ expOfEmb_injective α (h₁.trans h₂.symm)

/-- The coefficient of `m` in `monomialQSymSeries R α` is `1` if `compOfFinsupp m = α` and `0`
otherwise. -/
@[simp] theorem coeff_monomialQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+)
    (m : ℕ+ →₀ ℕ) :
    coeff m (monomialQSymSeries R α) = if compOfFinsupp m = α then 1 else 0 := by
  rw [monomialQSymSeries_eq_lsum_monomial, coeff_lsum]
  change (∑ᶠ i : Fin α.length ↪o ℕ+, coeff m (monomial (expOfEmb α i) (1 : R))) = _
  simp_rw [coeff_monomial]
  by_cases h : compOfFinsupp m = α
  · rw [ite_eq_left h]
    let i₀ : Fin α.length ↪o ℕ+ :=
      m.support.orderEmbOfFin (by rw [← length_compOfFinsupp, h])
    have hi₀ : expOfEmb α i₀ = m := (eq_expOfEmb_of_compOfFinsupp_eq h).symm
    rw [finsum_eq_single _ i₀]
    · simp [hi₀]
    · intro i hi
      have hne : m ≠ expOfEmb α i := fun heq ↦ hi (expOfEmb_injective α (heq.symm.trans hi₀.symm))
      simp [hne]
  · rw [ite_eq_right h]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    have hne : m ≠ expOfEmb α i := fun heq ↦ h (by rw [heq, compOfFinsupp_expOfEmb])
    simp [hne]

/-- The monomial quasisymmetric power series for the empty composition is `1`. -/
@[simp] theorem monomialQSymSeries_nil (R : Type*) [CommSemiring R] :
    monomialQSymSeries R [] = 1 := by
  ext m
  rw [coeff_monomialQSymSeries, coeff_one]
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : compOfFinsupp m ≠ [] := by
      intro hnil
      have hcard : m.support.card = 0 := by
        rw [← length_compOfFinsupp, hnil, List.length_nil]
      exact hm (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hcard))
    simp [hm, hne]

/-- The monomial quasisymmetric power series $M_\alpha$ is homogeneous of degree
`NSym.compWeight α`. -/
theorem isHomogeneous_monomialQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    IsHomogeneous (monomialQSymSeries R α) (NSym.compWeight α) := by
  intro m hm
  rw [coeff_monomialQSymSeries] at hm
  split_ifs at hm with h
  · have hwt : Finsupp.weight (1 : ℕ+ → ℕ) m = m.degree := by
      rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
      simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [hwt, ← compWeight_compOfFinsupp, h]
  · exact absurd rfl hm

/-- The monomial quasisymmetric power series $M_\alpha$ is quasisymmetric. -/
theorem isQuasisymmetric_monomialQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    IsQuasisymmetric (monomialQSymSeries R α) := by
  rw [isQuasisymmetric_iff_compOfFinsupp]
  refine ⟨IsHomogeneous.hasBoundedDegree (isHomogeneous_monomialQSymSeries R α), fun m ↦ ?_⟩
  rw [coeff_monomialQSymSeries, coeff_monomialQSymSeries, compOfFinsupp_canonicalMonomialExp]

/-- Every monomial quasisymmetric power series $M_\alpha$ belongs to
`PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`. -/
theorem monomialQSymSeries_mem_quasisymmetricSubalgebra (R : Type*) [CommSemiring R]
    (α : List ℕ+) :
    monomialQSymSeries R α ∈ quasisymmetricSubalgebra R :=
  (mem_quasisymmetricSubalgebra_iff _).mpr (isQuasisymmetric_monomialQSymSeries R α)

end MonomialSeries

/-! ### Subalgebra elements, basis, duality bridge, specialization, and grading -/

section SubalgebraAndGrading

/-- The monomial quasisymmetric function $M_\alpha$ as an element of
`PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`. -/
noncomputable def monomialQSym (R : Type*) [CommSemiring R] (α : List ℕ+) :
    quasisymmetricSubalgebra R :=
  ⟨monomialQSymSeries R α, monomialQSymSeries_mem_quasisymmetricSubalgebra R α⟩

/-- Definitional expansion of `PaperLib.MvPowerSeries.monomialQSym`. -/
theorem monomialQSym_def (R : Type*) [CommSemiring R] (α : List ℕ+) :
    monomialQSym R α =
      ⟨monomialQSymSeries R α, monomialQSymSeries_mem_quasisymmetricSubalgebra R α⟩ := by
  rfl

/-- Coercion of `monomialQSym R α` to `MvPowerSeries ℕ+ R` is `monomialQSymSeries R α`. -/
@[simp] theorem coe_monomialQSym (R : Type*) [CommSemiring R] (α : List ℕ+) :
    (monomialQSym R α : MvPowerSeries ℕ+ R) = monomialQSymSeries R α := by
  rfl

/-- The monomial quasisymmetric function indexed by the empty composition is `1`. -/
@[simp] theorem monomialQSym_nil (R : Type*) [CommSemiring R] :
    monomialQSym R [] = 1 := by
  apply Subtype.ext
  exact monomialQSymSeries_nil R

/-- The $R$-linear functional on `quasisymmetricSubalgebra R` extracting the coefficient of
$M_\alpha$, i.e., the monomial coefficient at `canonicalMonomialExp α`. -/
noncomputable def qsymCoeffM (R : Type*) [CommSemiring R] (α : List ℕ+) :
    quasisymmetricSubalgebra R →ₗ[R] R :=
  (coeff (canonicalMonomialExp α)).comp (quasisymmetricSubalgebra R).val.toLinearMap

/-- Evaluation of `qsymCoeffM R α` on an element of `quasisymmetricSubalgebra R`. -/
@[simp] theorem qsymCoeffM_apply (R : Type*) [CommSemiring R] (α : List ℕ+)
    (f : quasisymmetricSubalgebra R) :
    qsymCoeffM R α f = coeff (canonicalMonomialExp α) f.1 := by
  rfl

/-- Dual-basis pairing between `qsymCoeffM` and `monomialQSym`. -/
theorem qsymCoeffM_monomialQSym (R : Type*) [CommSemiring R] (α β : List ℕ+) :
    qsymCoeffM R α (monomialQSym R β) = if β = α then 1 else 0 := by
  rw [qsymCoeffM_apply, coe_monomialQSym, coeff_monomialQSymSeries,
    compOfFinsupp_canonicalMonomialExp]
  by_cases h : α = β
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Two quasisymmetric functions are equal if all their monomial-basis coordinates `qsymCoeffM`
agree. -/
theorem ext_qsymCoeffM {R : Type*} [CommSemiring R] {f g : quasisymmetricSubalgebra R}
    (h : ∀ α : List ℕ+, qsymCoeffM R α f = qsymCoeffM R α g) : f = g := by
  apply Subtype.ext
  ext m
  have hf := (isQuasisymmetric_iff_compOfFinsupp.mp
    ((mem_quasisymmetricSubalgebra_iff f.1).mp f.2)).2 m
  have hg := (isQuasisymmetric_iff_compOfFinsupp.mp
    ((mem_quasisymmetricSubalgebra_iff g.1).mp g.2)).2 m
  rw [hf, hg]
  exact h (compOfFinsupp m)

/-- Finite expansion of any quasisymmetric function `f` in the monomial basis up to any degree
bound `N` of `f`. -/
theorem eq_sum_qsymCoeffM_smul_monomialQSym {R : Type*} [CommSemiring R]
    (f : quasisymmetricSubalgebra R) {N : ℕ}
    (hN : ∀ m : ℕ+ →₀ ℕ, N < m.degree → coeff m f.1 = 0) :
    f = ∑ n ∈ Finset.range (N + 1),
      ∑ α ∈ NSym.compsOfWeight n, qsymCoeffM R α f • monomialQSym R α := by
  apply ext_qsymCoeffM
  intro β
  rw [map_sum]
  simp_rw [map_sum, map_smul, qsymCoeffM_monomialQSym, smul_eq_mul]
  by_cases hle : NSym.compWeight β ≤ N
  · have hmemN : NSym.compWeight β ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rw [Finset.sum_eq_single (NSym.compWeight β)]
    · rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hαβ; simp [hαβ]
      · intro hβ; exact absurd (NSym.mem_compsOfWeight_iff.mpr rfl) hβ
    · intro n _ hn
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : α ≠ β := fun h ↦ hn (by rw [← h, NSym.mem_compsOfWeight_iff.mp hα])
      simp [hne]
    · intro hnot; exact absurd hmemN hnot
  · have hgt : N < (canonicalMonomialExp β).degree := by
      rw [degree_canonicalMonomialExp]; omega
    rw [qsymCoeffM_apply, hN _ hgt]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ β := by
      intro h
      have hwn : NSym.compWeight β = n := by rw [← h]; exact NSym.mem_compsOfWeight_iff.mp hα
      have hlt : n < N + 1 := Finset.mem_range.mp hn
      omega
    simp [hne]

private theorem finite_support_qsymCoeffM {R : Type*} [CommSemiring R]
    (f : quasisymmetricSubalgebra R) :
    { α : List ℕ+ | qsymCoeffM R α f ≠ 0 }.Finite := by
  obtain ⟨N, hN⟩ := (hasBoundedDegree_def f.1).mp
    (((isQuasisymmetric_def f.1).mp ((mem_quasisymmetricSubalgebra_iff f.1).mp f.2)).1)
  refine Set.Finite.subset ((Finset.range (N + 1)).biUnion NSym.compsOfWeight).finite_toSet ?_
  intro α hα
  simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion,
    Set.mem_Iio, Finset.mem_coe, NSym.mem_compsOfWeight_iff] at hα ⊢
  refine ⟨NSym.compWeight α, ?_, rfl⟩
  by_contra hnot
  apply hα
  rw [qsymCoeffM_apply, coeff_apply]
  exact hN (canonicalMonomialExp α) (by rw [degree_canonicalMonomialExp]; omega)

/-- The canonical $R$-linear isomorphism `quasisymmetricSubalgebra R ≃ₗ[R] NSym.QSym R` sending
the monomial quasisymmetric power series $M_\alpha$ to `NSym.monomialQSym α`. -/
noncomputable def qsymLinearEquivNSymQSym (R : Type*) [CommSemiring R] :
    quasisymmetricSubalgebra R ≃ₗ[R] NSym.QSym R where
  toFun f := Finsupp.ofSupportFinite (fun α ↦ qsymCoeffM R α f) (finite_support_qsymCoeffM f)
  map_add' f g := by
    ext α
    simp [Finsupp.ofSupportFinite_coe]
  map_smul' r f := by
    ext α
    simp [Finsupp.ofSupportFinite_coe]
  invFun g := ∑ α ∈ g.support, g α • monomialQSym R α
  left_inv f := by
    obtain ⟨N, hN⟩ := (hasBoundedDegree_def f.1).mp
      (((isQuasisymmetric_def f.1).mp ((mem_quasisymmetricSubalgebra_iff f.1).mp f.2)).1)
    let g : NSym.QSym R :=
      Finsupp.ofSupportFinite (fun α ↦ qsymCoeffM R α f) (finite_support_qsymCoeffM f)
    change (∑ α ∈ g.support, g α • monomialQSym R α) = f
    have hsub : g.support ⊆ (Finset.range (N + 1)).biUnion NSym.compsOfWeight := by
      intro α hα
      rw [Finsupp.mem_support_iff] at hα
      rw [Finset.mem_biUnion]
      refine ⟨NSym.compWeight α, Finset.mem_range.mpr ?_, NSym.mem_compsOfWeight_iff.mpr rfl⟩
      by_contra hnot
      apply hα
      change qsymCoeffM R α f = 0
      rw [qsymCoeffM_apply, coeff_apply]
      exact hN (canonicalMonomialExp α) (by rw [degree_canonicalMonomialExp]; omega)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) NSym.compsOfWeight := by
      intro n₁ _ n₂ _ hne
      change Disjoint (NSym.compsOfWeight n₁) (NSym.compsOfWeight n₂)
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      exact hne ((NSym.mem_compsOfWeight_iff.mp h₁).symm.trans (NSym.mem_compsOfWeight_iff.mp h₂))
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_biUnion hdisj]
      symm
      exact eq_sum_qsymCoeffM_smul_monomialQSym f (fun m hm ↦ by rw [coeff_apply]; exact hN m hm)
    · intro α _ hnot
      have hzero : g α = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [hzero, zero_smul]
  right_inv g := by
    ext α
    change qsymCoeffM R α (∑ β ∈ g.support, g β • monomialQSym R β) = g α
    rw [map_sum]
    simp_rw [map_smul, qsymCoeffM_monomialQSym, smul_eq_mul]
    by_cases hα : α ∈ g.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro hnot; exact absurd hα hnot
    · rw [Finsupp.notMem_support_iff.mp hα]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
      simp [hne]

/-- Coordinate evaluation of `qsymLinearEquivNSymQSym R`. -/
@[simp] theorem qsymLinearEquivNSymQSym_apply_apply (R : Type*) [CommSemiring R]
    (f : quasisymmetricSubalgebra R) (α : List ℕ+) :
    qsymLinearEquivNSymQSym R f α = qsymCoeffM R α f := by
  rfl

/-- Compatibility of `qsymLinearEquivNSymQSym R` with `NSym.coeffM`. -/
@[simp] theorem coeffM_qsymLinearEquivNSymQSym (R : Type*) [CommSemiring R]
    (α : List ℕ+) (f : quasisymmetricSubalgebra R) :
    NSym.coeffM α (qsymLinearEquivNSymQSym R f) = qsymCoeffM R α f := by
  rfl

/-- `qsymLinearEquivNSymQSym R` sends `monomialQSym R α` to `NSym.monomialQSym α`. -/
@[simp] theorem qsymLinearEquivNSymQSym_monomialQSym (R : Type*) [CommSemiring R]
    (α : List ℕ+) :
    qsymLinearEquivNSymQSym R (monomialQSym R α) = NSym.monomialQSym α := by
  ext β
  rw [qsymLinearEquivNSymQSym_apply_apply, qsymCoeffM_monomialQSym, NSym.monomialQSym_def,
    Finsupp.single_apply]

/-- The inverse of `qsymLinearEquivNSymQSym R` sends `NSym.monomialQSym α` to
`monomialQSym R α`. -/
@[simp] theorem qsymLinearEquivNSymQSym_symm_monomialQSym (R : Type*) [CommSemiring R]
    (α : List ℕ+) :
    (qsymLinearEquivNSymQSym R).symm (NSym.monomialQSym α) = monomialQSym R α := by
  rw [← qsymLinearEquivNSymQSym_monomialQSym, LinearEquiv.symm_apply_apply]

/-- Explicit finite-sum formula for `(qsymLinearEquivNSymQSym R).symm`. -/
theorem qsymLinearEquivNSymQSym_symm_apply (R : Type*) [CommSemiring R] (g : NSym.QSym R) :
    (qsymLinearEquivNSymQSym R).symm g = ∑ α ∈ g.support, g α • monomialQSym R α := by
  rfl

/-- The monomial $R$-module basis $\{M_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of
`PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`. -/
noncomputable def monomialQSymBasis (R : Type*) [CommSemiring R] :
    Module.Basis (List ℕ+) R (quasisymmetricSubalgebra R) :=
  Module.Basis.ofRepr (qsymLinearEquivNSymQSym R)

/-- The basis vector of `monomialQSymBasis R` at `α` is `monomialQSym R α`. -/
@[simp] theorem monomialQSymBasis_apply (R : Type*) [CommSemiring R] (α : List ℕ+) :
    monomialQSymBasis R α = monomialQSym R α := by
  rw [Module.Basis.apply_eq_iff, monomialQSymBasis]
  change qsymLinearEquivNSymQSym R (monomialQSym R α) = Finsupp.single α 1
  rw [qsymLinearEquivNSymQSym_monomialQSym, NSym.monomialQSym_def]

/-- The representation equivalence of `monomialQSymBasis R` is `qsymLinearEquivNSymQSym R`. -/
theorem monomialQSymBasis_repr (R : Type*) [CommSemiring R] :
    (monomialQSymBasis R).repr = qsymLinearEquivNSymQSym R := by
  rfl

/-- The coordinates of `f` in `monomialQSymBasis R` are given by `qsymCoeffM R`. -/
@[simp] theorem monomialQSymBasis_repr_apply (R : Type*) [CommSemiring R]
    (f : quasisymmetricSubalgebra R) (α : List ℕ+) :
    (monomialQSymBasis R).repr f α = qsymCoeffM R α f := by
  rfl

/-- Principal specialization $\zeta_Q(M_\alpha)$: evaluates to `1` if $\alpha$ has at most one
part (`α.length ≤ 1`) and `0` otherwise. -/
theorem zetaAlgHom_monomialQSym (R : Type*) [CommSemiring R] (α : List ℕ+) :
    zetaAlgHom R (monomialQSym R α) = if α.length ≤ 1 then 1 else 0 := by
  rw [zetaAlgHom_apply, coe_monomialQSym, zetaBounded_def]
  have hterm : ∀ k : ℕ,
      monomialQSymSeries R α (Finsupp.single (1 : ℕ+) k) =
        if compOfFinsupp (Finsupp.single (1 : ℕ+) k) = α then (1 : R) else 0 := fun k ↦ by
    change coeff (Finsupp.single (1 : ℕ+) k) (monomialQSymSeries R α) = _
    exact coeff_monomialQSymSeries R α (Finsupp.single (1 : ℕ+) k)
  simp_rw [hterm]
  cases α with
  | nil =>
    simp only [List.length_nil, Nat.zero_le, ite_true]
    rw [finsum_eq_single _ 0]
    · simp
    · intro k hk
      have hpos : 0 < k := Nat.pos_of_ne_zero hk
      have hcomp : compOfFinsupp (Finsupp.single (1 : ℕ+) k) = [Nat.toPNat k hpos] :=
        compOfFinsupp_single 1 (Nat.toPNat k hpos)
      simp [hcomp]
  | cons a tl =>
    cases tl with
    | nil =>
      simp only [List.length_singleton, le_refl, ite_true]
      rw [finsum_eq_single _ (a : ℕ)]
      · have hcomp : compOfFinsupp (Finsupp.single (1 : ℕ+) (a : ℕ)) = [a] :=
          compOfFinsupp_single 1 a
        simp [hcomp]
      · intro k hk
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hcomp : compOfFinsupp (Finsupp.single (1 : ℕ+) k) = [Nat.toPNat k hpos] :=
            compOfFinsupp_single 1 (Nat.toPNat k hpos)
          have hne : ([Nat.toPNat k hpos] : List ℕ+) ≠ [a] := by
            intro h
            have hval : ((Nat.toPNat k hpos : ℕ+) : ℕ) = (a : ℕ) :=
              congrArg (fun x : ℕ+ ↦ (x : ℕ)) (List.cons.inj h).1
            exact hk hval
          rw [hcomp, ite_eq_right hne]
    | cons b rest =>
      have hnot : ¬ (a :: b :: rest).length ≤ 1 := by simp
      rw [ite_eq_right hnot]
      refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
      have hne : compOfFinsupp (Finsupp.single (1 : ℕ+) k) ≠ a :: b :: rest := by
        intro heq
        have hlen := congrArg List.length heq
        rw [length_compOfFinsupp] at hlen
        have hle : (Finsupp.single (1 : ℕ+) k).support.card ≤ 1 :=
          Finset.card_le_one.mpr fun x hx y hy ↦ by
            have hx' := Finsupp.support_single_subset hx
            have hy' := Finsupp.support_single_subset hy
            simp only [Finset.mem_singleton] at hx' hy'
            exact hx'.trans hy'.symm
        simp only [List.length_cons] at hlen
        omega
      simp [hne]

/-- The degree-$n$ homogeneous submodule of `quasisymmetricSubalgebra R`, consisting of
quasisymmetric functions whose underlying power series is homogeneous of degree `n`. -/
def qsymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule R (quasisymmetricSubalgebra R) where
  carrier := { f : quasisymmetricSubalgebra R | IsHomogeneous f.1 n }
  zero_mem' := fun hm ↦ by simp at hm
  add_mem' hf hg := hf.add hg
  smul_mem' r f hf := fun hm ↦ by
    apply hf
    intro h0
    apply hm
    change coeff _ (r • f.1) = 0
    rw [map_smul, h0, smul_zero]

/-- Membership characterization for `qsymHomogeneous R n`. -/
@[simp] theorem mem_qsymHomogeneous_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {f : quasisymmetricSubalgebra R} :
    f ∈ qsymHomogeneous R n ↔ IsHomogeneous f.1 n := by
  rfl

/-- Every monomial quasisymmetric function $M_\alpha$ lies in the homogeneous component of degree
`NSym.compWeight α`. -/
theorem monomialQSym_mem_qsymHomogeneous (R : Type*) [CommSemiring R] (α : List ℕ+) :
    monomialQSym R α ∈ qsymHomogeneous R (NSym.compWeight α) :=
  mem_qsymHomogeneous_iff.mpr (isHomogeneous_monomialQSymSeries R α)

/-- The degree-$n$ homogeneous component of `quasisymmetricSubalgebra R` is the $R$-span of
$\{M_\alpha : \mathrm{wt}(\alpha) = n\}$. -/
theorem qsymHomogeneous_eq_span_compsOfWeight (R : Type*) [CommSemiring R] (n : ℕ) :
    qsymHomogeneous R n =
      Submodule.span R (monomialQSym R '' (NSym.compsOfWeight n : Set (List ℕ+))) := by
  apply le_antisymm
  · intro f hf
    have hhom : IsHomogeneous f.1 n := mem_qsymHomogeneous_iff.mp hf
    have hsum : f = ∑ k ∈ Finset.range (n + 1),
        ∑ α ∈ NSym.compsOfWeight k, qsymCoeffM R α f • monomialQSym R α :=
      eq_sum_qsymCoeffM_smul_monomialQSym f fun m hm ↦ hhom.coeff_eq_zero hm.ne'
    rw [hsum]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun α hα ↦ ?_
    by_cases hkn : k = n
    · subst hkn
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩)
    · have hzero : qsymCoeffM R α f = 0 := by
        rw [qsymCoeffM_apply]
        apply hhom.coeff_eq_zero
        rw [degree_canonicalMonomialExp, NSym.mem_compsOfWeight_iff.mp hα]
        exact hkn
      rw [hzero, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe, mem_qsymHomogeneous_iff, coe_monomialQSym]
    rw [← NSym.mem_compsOfWeight_iff.mp hα]
    exact isHomogeneous_monomialQSymSeries R α

/-- The homogeneous components `qsymHomogeneous R` form an internal direct sum decomposition of
`quasisymmetricSubalgebra R`. -/
theorem isInternal_qsymHomogeneous (R : Type*) [CommSemiring R] :
    DirectSum.IsInternal (qsymHomogeneous R) := by
  constructor
  · intro x y hxy
    ext n m
    by_cases hm : m.degree = n
    · have hcoeff : ∀ z : DirectSum ℕ (fun k ↦ qsymHomogeneous R k),
          coeff m (DirectSum.coeAddMonoidHom (qsymHomogeneous R) z).1 = coeff m (z n).1.1 := by
        intro z
        refine DirectSum.induction_on z ?_ ?_ ?_
        · simp
        · intro k a
          rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_apply]
          split_ifs with hkn
          · subst hkn; simp
          · have ha : IsHomogeneous a.1.1 k := mem_qsymHomogeneous_iff.mp a.2
            rw [ha.coeff_eq_zero (by omega)]
            simp
        · intro z₁ z₂ ih₁ ih₂
          simp [map_add, ih₁, ih₂]
      rw [← hcoeff x, ← hcoeff y, hxy]
    · have hx : IsHomogeneous (x n).1.1 n := mem_qsymHomogeneous_iff.mp (x n).2
      have hy : IsHomogeneous (y n).1.1 n := mem_qsymHomogeneous_iff.mp (y n).2
      rw [hx.coeff_eq_zero hm, hy.coeff_eq_zero hm]
  · intro f
    obtain ⟨N, hN⟩ := (hasBoundedDegree_def f.1).mp
      (((isQuasisymmetric_def f.1).mp ((mem_quasisymmetricSubalgebra_iff f.1).mp f.2)).1)
    have hmem : ∀ n : ℕ,
        (∑ α ∈ NSym.compsOfWeight n, qsymCoeffM R α f • monomialQSym R α) ∈
          qsymHomogeneous R n := by
      intro n
      refine Submodule.sum_mem (qsymHomogeneous R n) fun α hα ↦
        Submodule.smul_mem (qsymHomogeneous R n) _ ?_
      rw [mem_qsymHomogeneous_iff, coe_monomialQSym, ← NSym.mem_compsOfWeight_iff.mp hα]
      exact isHomogeneous_monomialQSymSeries R α
    refine ⟨∑ n ∈ Finset.range (N + 1),
      DirectSum.of (fun k ↦ qsymHomogeneous R k) n ⟨_, hmem n⟩, ?_⟩
    rw [map_sum]
    simp_rw [DirectSum.coeAddMonoidHom_of]
    exact (eq_sum_qsymCoeffM_smul_monomialQSym f
      (fun m hm ↦ by rw [coeff_apply]; exact hN m hm)).symm

/-- The graded algebra structure on `PaperLib.MvPowerSeries.quasisymmetricSubalgebra R` given by
the homogeneous degree-$n$ submodules `qsymHomogeneous R`. -/
noncomputable instance instGradedAlgebraQsymHomogeneous (R : Type*) [CommSemiring R] :
    GradedAlgebra (qsymHomogeneous R) :=
  let _ : SetLike.GradedMonoid (qsymHomogeneous R) :=
    { one_mem := mem_qsymHomogeneous_iff.mpr fun {m} hm ↦ by
        change coeff m (1 : MvPowerSeries ℕ+ R) ≠ 0 at hm
        rw [coeff_one] at hm
        split_ifs at hm with h
        · subst h; simp
        · exact absurd rfl hm
      mul_mem := fun _ _ _ _ hf hg ↦
        mem_qsymHomogeneous_iff.mpr
          (_root_.MvPowerSeries.IsHomogeneous.mul
            (mem_qsymHomogeneous_iff.mp hf) (mem_qsymHomogeneous_iff.mp hg)) }
  (isInternal_qsymHomogeneous R).gradedAlgebra

end SubalgebraAndGrading

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- Non-symmetry witness: over any nontrivial commutative semiring `R`, $M_{(1,2)} \neq M_{(2,1)}$
in `quasisymmetricSubalgebra R`. -/
theorem monomialQSym_one_two_ne_two_one (R : Type*) [CommSemiring R] [Nontrivial R] :
    monomialQSym R [(1 : ℕ+), 2] ≠ monomialQSym R [(2 : ℕ+), 1] := by
  intro h
  have hc := congrArg (qsymCoeffM R [(1 : ℕ+), 2]) h
  simp only [qsymCoeffM_monomialQSym, ite_true] at hc
  have hne : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(1 : ℕ+), 2] := by decide
  rw [ite_eq_right hne] at hc
  exact one_ne_zero hc

/-- Concrete principal specialization witness: $\zeta_Q(M_{(1,1)}) = 0$. -/
theorem zetaAlgHom_monomialQSym_one_one (R : Type*) [CommSemiring R] :
    zetaAlgHom R (monomialQSym R [(1 : ℕ+), 1]) = 0 := by
  rw [zetaAlgHom_monomialQSym]
  simp

/-- Concrete principal specialization witness: $\zeta_Q(M_{(2)}) = 1$. -/
theorem zetaAlgHom_monomialQSym_two (R : Type*) [CommSemiring R] :
    zetaAlgHom R (monomialQSym R [(2 : ℕ+)]) = 1 := by
  rw [zetaAlgHom_monomialQSym]
  simp

end Witnesses

end PaperLib.MvPowerSeries

end
