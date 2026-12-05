module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Configuration.MOLS

/-!
# Orthogonal Arrays, Autotopy Groups, MOLS Equivalences, and the MacNeish–Mann Bound

General matrix orthogonal arrays (`LatinSquare.IsOrthogonalArray`), strength-`2` index-`1`
projection-family orthogonal arrays (`LatinSquare.OrthogonalArray2`) with their isotopisms and
autotopy groups, constructive bridges to homogeneous and heterogeneous mutually orthogonal Latin
squares, and the Bose–Shrikhande and MacNeish–Mann lower bounds on `LatinSquare.maxMOLS`.

## Main declarations

- `LatinSquare.IsOrthogonalArray`, `LatinSquare.isOrthogonalArray_iff_of_finite`,
  `LatinSquare.isOrthogonalArray_iff_card_filter`, `LatinSquare.IsOrthogonalArray.card_eq`,
  `LatinSquare.IsOrthogonalArray.nat_card_eq`,
  `LatinSquare.exists_isOrthogonalArray_and_not_zmodThree`.
- `LatinSquare.fin_zero_ne_one`, `LatinSquare.OrthogonalArray2`,
  `LatinSquare.OrthogonalArray2.pairEquiv`, `LatinSquare.OrthogonalArray2.nat_card_S`,
  `LatinSquare.OrthogonalArray2.nonempty_S`, `LatinSquare.OrthogonalArray2.π_surjective`,
  `LatinSquare.OrthogonalArray2.tupleEmbed`, `LatinSquare.OrthogonalArray2.tupleEmbed_injective`,
  `LatinSquare.OrthogonalArray2.isOrthogonalArray_of_equiv`,
  `LatinSquare.OrthogonalArray2.prod`, `LatinSquare.OrthogonalArray2.pi`.
- `LatinSquare.OrthogonalArray2.Isotopism`, `LatinSquare.OrthogonalArray2.Isotopism.ext_σ`,
  `LatinSquare.OrthogonalArray2.Isotopism.ext_pair`, `LatinSquare.OrthogonalArray2.Isotopic`,
  `LatinSquare.OrthogonalArray2.isotopic_equivalence`,
  `LatinSquare.OrthogonalArray2.isotopicSetoid`, `LatinSquare.OrthogonalArray2.Autotopy`,
  `LatinSquare.OrthogonalArray2.mem_autotopy_iff`,
  `LatinSquare.OrthogonalArray2.instMulActionAutotopyS`, `LatinSquare.OrthogonalArray2.π_smul`,
  `LatinSquare.OrthogonalArray2.autotopyEquivSelfIsotopism`,
  `LatinSquare.OrthogonalArray2.pair_restrict_injective`,
  `LatinSquare.OrthogonalArray2.Isotopism.autotopyMulEquiv`.
- `LatinSquare.HetMOLS`, `LatinSquare.HetMOLS.Isotopism`, `LatinSquare.HetMOLS.Isotopic`,
  `LatinSquare.HetMOLS.toOA`, `LatinSquare.OrthogonalArray2.toHetMOLS`,
  `LatinSquare.HetMOLS.isotopismEquiv`, `LatinSquare.HetMOLS.isotopic_iff_toOA_isotopic`,
  `LatinSquare.hetMOLSQuotientEquiv`, `LatinSquare.OrthogonalArray2.ofMOLS`,
  `LatinSquare.OrthogonalArray2.toMOLS`,
  `LatinSquare.OrthogonalArray2.areMutuallyOrthogonal_toMOLS`,
  `LatinSquare.OrthogonalArray2.isotopismOfMOLSToMOLS`,
  `LatinSquare.OrthogonalArray2.isotopismToMOLS`.
- `LatinSquare.molsSet`, `LatinSquare.maxMOLS`, `LatinSquare.bddAbove_molsSet`,
  `LatinSquare.maxMOLS_le_sub_one`, `LatinSquare.le_maxMOLS_of_areMutuallyOrthogonal`,
  `LatinSquare.exists_areMutuallyOrthogonal_maxMOLS`, `LatinSquare.maxMOLS_prime_pow`,
  `LatinSquare.maxMOLS_two`, `LatinSquare.min_maxMOLS_le_maxMOLS_mul`,
  `LatinSquare.le_maxMOLS_prod`, `LatinSquare.macneishBound`,
  `LatinSquare.primeFactors_nonempty_of_two_le`, `LatinSquare.macneishBound_le_pow_sub_one`,
  `LatinSquare.exists_primeFactor_macneishBound_eq`, `LatinSquare.macneishBound_le_maxMOLS`,
  `LatinSquare.macneishBound_105`.
-/

@[expose] public section

universe u v w

namespace LatinSquare

/-! ### General matrix orthogonal arrays -/

section MatrixOrthogonalArray

/-- A `c × |D|` matrix `A : Fin c → D → α` is an orthogonal array of strength `d` and index `lam`
when every `d`-row restriction attains every tuple `v : Fin d → α` on `lam` finite columns. -/
def IsOrthogonalArray {D α : Type*} (c d lam : ℕ) (A : Fin c → D → α) : Prop :=
  ∀ (f : Fin d ↪ Fin c) (v : Fin d → α),
    Finite {col : D // ∀ k : Fin d, A (f k) col = v k} ∧
      Nat.card {col : D // ∀ k : Fin d, A (f k) col = v k} = lam

lemma isOrthogonalArray_def {D α : Type*} (c d lam : ℕ) (A : Fin c → D → α) :
    IsOrthogonalArray c d lam A = ∀ (f : Fin d ↪ Fin c) (v : Fin d → α),
      Finite {col : D // ∀ k : Fin d, A (f k) col = v k} ∧
        Nat.card {col : D // ∀ k : Fin d, A (f k) col = v k} = lam := rfl

@[simp, grind =] lemma isOrthogonalArray_iff {D α : Type*} {c d lam : ℕ} {A : Fin c → D → α} :
    IsOrthogonalArray c d lam A ↔ ∀ (f : Fin d ↪ Fin c) (v : Fin d → α),
      Finite {col : D // ∀ k : Fin d, A (f k) col = v k} ∧
        Nat.card {col : D // ∀ k : Fin d, A (f k) col = v k} = lam := Iff.rfl

/-- On `[Finite D]`, `IsOrthogonalArray` reduces to `Nat.card {col // ...} = lam`. -/
theorem isOrthogonalArray_iff_of_finite {D α : Type*} [Finite D] {c d lam : ℕ}
    {A : Fin c → D → α} :
    IsOrthogonalArray c d lam A ↔ ∀ (f : Fin d ↪ Fin c) (v : Fin d → α),
      Nat.card {col : D // ∀ k : Fin d, A (f k) col = v k} = lam :=
  ⟨fun h f v ↦ (h f v).2, fun h f v ↦ ⟨Subtype.finite, h f v⟩⟩

/-- Decidable `Finset.filter` characterization of `IsOrthogonalArray` over `[Fintype D]`. -/
theorem isOrthogonalArray_iff_card_filter {D α : Type*} [Fintype D] [DecidableEq α] {c d lam : ℕ}
    {A : Fin c → D → α} :
    IsOrthogonalArray c d lam A ↔ ∀ (f : Fin d ↪ Fin c) (v : Fin d → α),
      (Finset.univ.filter (fun col : D ↦ ∀ k : Fin d, A (f k) col = v k)).card = lam := by
  rw [isOrthogonalArray_iff_of_finite]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Counting identity: when `d ≤ c`, `Fintype.card D = lam * Fintype.card α ^ d`. -/
theorem IsOrthogonalArray.card_eq {D α : Type*} [Fintype D] [Fintype α] {c d lam : ℕ}
    {A : Fin c → D → α} (hdc : d ≤ c) (hA : IsOrthogonalArray c d lam A) :
    Fintype.card D = lam * Fintype.card α ^ d := by
  classical
  let f : Fin d ↪ Fin c := Fin.castLEEmb hdc
  let p : D → Fin d → α := fun col k ↦ A (f k) col
  have hfib : ∀ v : Fin d → α, Fintype.card {col : D // p col = v} = lam := fun v ↦ by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ funext_iff),
      ← Nat.card_eq_fintype_card]
    exact (hA f v).2
  calc
    Fintype.card D = Fintype.card (Σ v : Fin d → α, {col : D // p col = v}) :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv p).symm
    _ = ∑ v : Fin d → α, Fintype.card {col : D // p col = v} := Fintype.card_sigma
    _ = ∑ _ : Fin d → α, lam := Finset.sum_congr rfl fun v _ ↦ hfib v
    _ = Fintype.card (Fin d → α) * lam := by simp
    _ = lam * Fintype.card α ^ d := by rw [Fintype.card_fun, Fintype.card_fin, mul_comm]

/-- `Nat.card` size formula on `[Finite D] [Finite α]` with `d ≤ c`. -/
theorem IsOrthogonalArray.nat_card_eq {D α : Type*} [Finite D] [Finite α] {c d lam : ℕ}
    {A : Fin c → D → α} (hdc : d ≤ c) (hA : IsOrthogonalArray c d lam A) :
    Nat.card D = lam * Nat.card α ^ d := by
  cases nonempty_fintype D; cases nonempty_fintype α
  simp only [Nat.card_eq_fintype_card]; exact hA.card_eq hdc

end MatrixOrthogonalArray

/-! ### Projection-family orthogonal arrays of strength `2` and index `1` -/

/-- Distinctness `(0 : Fin (q + 2)) ≠ 1` of the first two constraint indices. -/
theorem fin_zero_ne_one {q : ℕ} : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)

private lemma fin_one_eq_mk (q : ℕ) :
    (1 : Fin (q + 2)) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ q)⟩ := by ext; simp

/-- A projection-family orthogonal array `(S, X_i, π_i)` of `(q + 2)` constraints, `n` levels,
strength `2`, and index `1` (`(q + 2)-OA(n)`). -/
structure OrthogonalArray2 (q n : ℕ) where
  /-- The underlying set of runs (columns) of the orthogonal array. -/
  S : Type u
  /-- The `i`-th coordinate level set for `i : Fin (q + 2)`. -/
  X : Fin (q + 2) → Type u
  /-- The `i`-th coordinate projection `S → X i`. -/
  π : ∀ i : Fin (q + 2), S → X i
  /-- Every level set `X i` is finite. -/
  finite_level : ∀ i : Fin (q + 2), Finite (X i)
  /-- Every level set `X i` has cardinality `n`. -/
  card_level : ∀ i : Fin (q + 2), Nat.card (X i) = n
  /-- Any two distinct projections jointly form a bijection `S → X i × X j`. -/
  pair_bijective : ∀ ⦃i j : Fin (q + 2)⦄, i ≠ j → Function.Bijective (fun s ↦ (π i s, π j s))

namespace OrthogonalArray2

section Basic

variable {q m n : ℕ} (A : OrthogonalArray2.{u} q n)

/-- Every coordinate level `A.X i` of an `OrthogonalArray2` is finite. -/
instance instFiniteLevel (i : Fin (q + 2)) : Finite (A.X i) := A.finite_level i

/-- Canonical bijection `A.S ≃ A.X i × A.X j` induced by distinct coordinates `i ≠ j`. -/
noncomputable def pairEquiv {i j : Fin (q + 2)} (hij : i ≠ j) : A.S ≃ A.X i × A.X j :=
  Equiv.ofBijective (fun s ↦ (A.π i s, A.π j s)) (A.pair_bijective hij)

lemma pairEquiv_def {i j : Fin (q + 2)} (hij : i ≠ j) :
    A.pairEquiv hij = Equiv.ofBijective (fun s ↦ (A.π i s, A.π j s)) (A.pair_bijective hij) := rfl

@[simp, grind =] lemma pairEquiv_apply {i j : Fin (q + 2)} (hij : i ≠ j) (s : A.S) :
    A.pairEquiv hij s = (A.π i s, A.π j s) := rfl

@[simp, grind =] lemma π_fst_pairEquiv_symm {i j : Fin (q + 2)} (hij : i ≠ j) (p : A.X i × A.X j) :
    A.π i ((A.pairEquiv hij).symm p) = p.1 :=
  congrArg Prod.fst ((A.pairEquiv hij).apply_symm_apply p)

@[simp, grind =] lemma π_snd_pairEquiv_symm {i j : Fin (q + 2)} (hij : i ≠ j) (p : A.X i × A.X j) :
    A.π j ((A.pairEquiv hij).symm p) = p.2 :=
  congrArg Prod.snd ((A.pairEquiv hij).apply_symm_apply p)

@[simp, grind =] lemma pairEquiv_symm_π {i j : Fin (q + 2)} (hij : i ≠ j) (s : A.S) :
    (A.pairEquiv hij).symm (A.π i s, A.π j s) = s := (A.pairEquiv hij).symm_apply_apply s

private lemma pairEquiv_symm_swap {i j : Fin (q + 2)} (hij : i ≠ j) (x : A.X i) (y : A.X j) :
    (A.pairEquiv hij).symm (x, y) = (A.pairEquiv hij.symm).symm (y, x) :=
  (A.pairEquiv hij).injective <| by
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (A.π_snd_pairEquiv_symm hij.symm (y, x)).symm
      (A.π_fst_pairEquiv_symm hij.symm (y, x)).symm

private lemma bijective_π_pairEquiv_symm_right {i j k : Fin (q + 2)} (hij : i ≠ j) (hik : i ≠ k)
    (x : A.X i) : Function.Bijective (fun y : A.X j ↦ A.π k ((A.pairEquiv hij).symm (x, y))) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ A.π j ((A.pairEquiv hik).symm (x, z)), fun y ↦ ?_, fun z ↦ ?_⟩
  · dsimp only; set s := (A.pairEquiv hij).symm (x, y)
    have hx : x = A.π i s := (A.π_fst_pairEquiv_symm hij (x, y)).symm
    rw [hx, A.pairEquiv_symm_π hik, A.π_snd_pairEquiv_symm hij]
  · dsimp only; set t := (A.pairEquiv hik).symm (x, z)
    have hx : x = A.π i t := (A.π_fst_pairEquiv_symm hik (x, z)).symm
    rw [hx, A.pairEquiv_symm_π hij, A.π_snd_pairEquiv_symm hik]

private lemma bijective_π_pairEquiv_symm_left {i j k : Fin (q + 2)} (hij : i ≠ j) (hjk : j ≠ k)
    (y : A.X j) : Function.Bijective (fun x : A.X i ↦ A.π k ((A.pairEquiv hij).symm (x, y))) := by
  have hswap : (fun x ↦ A.π k ((A.pairEquiv hij).symm (x, y))) =
      fun x ↦ A.π k ((A.pairEquiv hij.symm).symm (y, x)) :=
    funext fun x ↦ congrArg (A.π k) (pairEquiv_symm_swap A hij x y)
  rw [hswap]; exact bijective_π_pairEquiv_symm_right A hij.symm hjk y

/-- The run set `A.S` of an `OrthogonalArray2` is finite. -/
instance instFiniteS : Finite A.S :=
  Finite.of_equiv (A.X 0 × A.X 1) (A.pairEquiv fin_zero_ne_one).symm

/-- The run set `A.S` of an `OrthogonalArray2 q n` has cardinality `n ^ 2`. -/
theorem nat_card_S : Nat.card A.S = n ^ 2 := by
  rw [Nat.card_congr (A.pairEquiv fin_zero_ne_one), Nat.card_prod, A.card_level 0, A.card_level 1,
    sq]

/-- Every level set `A.X i` of an `OrthogonalArray2 q n` with `0 < n` is nonempty. -/
theorem nonempty_level (hn : 0 < n) (i : Fin (q + 2)) : Nonempty (A.X i) :=
  (Nat.card_pos_iff.mp (by rw [A.card_level i]; exact hn)).1

/-- The run set `A.S` of an `OrthogonalArray2 q n` with `0 < n` is nonempty. -/
theorem nonempty_S (hn : 0 < n) : Nonempty A.S :=
  (Nat.card_pos_iff.mp (by rw [A.nat_card_S]; exact pow_pos hn 2)).1

/-- Every coordinate projection `A.π i : A.S → A.X i` is surjective. -/
theorem π_surjective (i : Fin (q + 2)) : Function.Surjective (A.π i) := fun x ↦ by
  have hne_i : Nonempty (A.X i) := ⟨x⟩
  have hn : 0 < n := A.card_level i ▸ Nat.card_pos
  let j : Fin (q + 2) := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    dsimp only [j]; split_ifs with hi
    · exact hi ▸ fin_zero_ne_one
    · exact hi
  obtain ⟨y⟩ := A.nonempty_level hn j
  exact ⟨(A.pairEquiv hij).symm (x, y), A.π_fst_pairEquiv_symm hij (x, y)⟩

/-- Embedding of `A.S` into `∀ i : Fin (q + 2), A.X i` via `A.π`. -/
def tupleEmbed (s : A.S) (i : Fin (q + 2)) : A.X i := A.π i s

lemma tupleEmbed_def (s : A.S) (i : Fin (q + 2)) : A.tupleEmbed s i = A.π i s := rfl

@[simp, grind =] lemma tupleEmbed_apply (s : A.S) (i : Fin (q + 2)) :
    A.tupleEmbed s i = A.π i s := rfl

/-- The joint projection map `A.tupleEmbed : A.S → ∀ i, A.X i` is injective. -/
theorem tupleEmbed_injective : Function.Injective A.tupleEmbed := fun _ _ h ↦
  (A.pair_bijective fin_zero_ne_one).injective (Prod.ext (congrFun h 0) (congrFun h 1))

/-- Transporting levels via `e : ∀ i, A.X i ≃ α` produces an `IsOrthogonalArray (q + 2) 2 1`. -/
theorem isOrthogonalArray_of_equiv {α : Type*} (e : ∀ i : Fin (q + 2), A.X i ≃ α) :
    IsOrthogonalArray (q + 2) 2 1 (fun i s ↦ e i (A.π i s)) := by
  rw [isOrthogonalArray_iff_of_finite]; intro f v
  have hf : f 0 ≠ f 1 := f.injective.ne (by decide)
  let s₀ : A.S := (A.pairEquiv hf).symm ((e (f 0)).symm (v 0), (e (f 1)).symm (v 1))
  have hs₀ : ∀ s : A.S, (∀ k : Fin 2, e (f k) (A.π (f k) s) = v k) ↔ s = s₀ := fun s ↦ by
    rw [Fin.forall_fin_two, ← (e (f 0)).eq_symm_apply, ← (e (f 1)).eq_symm_apply,
      ← Prod.mk.injEq, ← A.pairEquiv_apply hf, ← Equiv.eq_symm_apply]
  let huniq : Unique {s : A.S // ∀ k : Fin 2, e (f k) (A.π (f k) s) = v k} :=
    ⟨⟨⟨s₀, (hs₀ s₀).mpr rfl⟩⟩, fun ⟨s, hs⟩ ↦ Subtype.ext ((hs₀ s).mp hs)⟩
  exact Nat.card_unique

/-- Binary direct product of `(q + 2)-OA(m)` and `(q + 2)-OA(n)` into `(q + 2)-OA(m * n)`. -/
def prod (A : OrthogonalArray2.{u} q m) (B : OrthogonalArray2.{u} q n) :
    OrthogonalArray2.{u} q (m * n) where
  S := A.S × B.S
  X i := A.X i × B.X i
  π i p := (A.π i p.1, B.π i p.2)
  finite_level _ := inferInstance
  card_level i := by rw [Nat.card_prod, A.card_level i, B.card_level i]
  pair_bijective {i j} hij :=
    (Equiv.prodProdProdComm (A.X i) (B.X i) (A.X j) (B.X j)).symm.bijective.comp
      ((A.pair_bijective hij).prodMap (B.pair_bijective hij))

lemma prod_def (A : OrthogonalArray2.{u} q m) (B : OrthogonalArray2.{u} q n) :
    A.prod B = ⟨A.S × B.S, fun i ↦ A.X i × B.X i, fun i p ↦ (A.π i p.1, B.π i p.2),
      (A.prod B).finite_level, (A.prod B).card_level, (A.prod B).pair_bijective⟩ := rfl

@[simp, grind =] lemma prod_π (A : OrthogonalArray2.{u} q m) (B : OrthogonalArray2.{u} q n)
    (i : Fin (q + 2)) (p : A.S × B.S) : (A.prod B).π i p = (A.π i p.1, B.π i p.2) := rfl

/-- Finite indexed product of `(q + 2)-OA(n k)` across `k : ι` into `(q + 2)-OA(∏ k, n k)`. -/
def pi {ι : Type u} [Fintype ι] {n : ι → ℕ}
    (F : ∀ k : ι, OrthogonalArray2.{u} q (n k)) : OrthogonalArray2.{u} q (∏ k, n k) where
  S := ∀ k : ι, (F k).S
  X i := ∀ k : ι, (F k).X i
  π i s k := (F k).π i (s k)
  finite_level _ := inferInstance
  card_level i := by
    classical
    let _ : ∀ k : ι, Fintype ((F k).X i) := fun k ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← Nat.card_eq_fintype_card, (F k).card_level i]
  pair_bijective {i j} hij :=
    ((Equiv.piCongrRight fun k ↦ (F k).pairEquiv hij).trans
      ⟨fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2), fun p k ↦ (p.1 k, p.2 k),
        fun _ ↦ rfl, fun _ ↦ rfl⟩).bijective

lemma pi_def {ι : Type u} [Fintype ι] {n : ι → ℕ} (F : ∀ k : ι, OrthogonalArray2.{u} q (n k)) :
    pi F = ⟨∀ k : ι, (F k).S, fun i ↦ ∀ k : ι, (F k).X i, fun i s k ↦ (F k).π i (s k),
      (pi F).finite_level, (pi F).card_level, (pi F).pair_bijective⟩ := rfl

@[simp, grind =] lemma pi_π {ι : Type u} [Fintype ι] {n : ι → ℕ}
    (F : ∀ k : ι, OrthogonalArray2.{u} q (n k)) (i : Fin (q + 2)) (s : ∀ k : ι, (F k).S)
    (k : ι) : (pi F).π i s k = (F k).π i (s k) := rfl

end Basic

/-! ### Isotopisms, unique determination, and autotopy groups -/

section IsotopismAndAutotopy

variable {q n : ℕ}

/-- An isotopism between orthogonal arrays `A` and `B`: bijections `σ : A.S ≃ B.S` and
`σX i : A.X i ≃ B.X i` intertwining `B.π i (σ s) = σX i (A.π i s)`. -/
@[ext]
structure Isotopism (A : OrthogonalArray2.{u} q n) (B : OrthogonalArray2.{v} q n) where
  /-- Bijection between the run sets `A.S` and `B.S`. -/
  σ : A.S ≃ B.S
  /-- Coordinate level bijections `A.X i ≃ B.X i`. -/
  σX : ∀ i : Fin (q + 2), A.X i ≃ B.X i
  /-- Intertwining relation `B.π i (σ s) = σX i (A.π i s)`. -/
  comm : ∀ (i : Fin (q + 2)) (s : A.S), B.π i (σ s) = σX i (A.π i s)

namespace Isotopism

variable {A : OrthogonalArray2.{u} q n} {B : OrthogonalArray2.{v} q n}
  {C : OrthogonalArray2.{w} q n}

/-- Identity isotopism on an `OrthogonalArray2`. -/
def refl (A : OrthogonalArray2.{u} q n) : A.Isotopism A :=
  ⟨Equiv.refl A.S, fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩

lemma refl_def (A : OrthogonalArray2.{u} q n) :
    refl A = ⟨Equiv.refl A.S, fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩ := rfl

@[simp] lemma refl_σ (A : OrthogonalArray2.{u} q n) : (refl A).σ = Equiv.refl A.S := rfl

@[simp] lemma refl_σX (A : OrthogonalArray2.{u} q n) (i : Fin (q + 2)) :
    (refl A).σX i = Equiv.refl (A.X i) := rfl

/-- Inverse of an isotopism `φ : A.Isotopism B`. -/
def symm (φ : A.Isotopism B) : B.Isotopism A :=
  ⟨φ.σ.symm, fun i ↦ (φ.σX i).symm,
    fun i s ↦ by rw [Equiv.eq_symm_apply, ← φ.comm, φ.σ.apply_symm_apply]⟩

lemma symm_def (φ : A.Isotopism B) :
    φ.symm = ⟨φ.σ.symm, fun i ↦ (φ.σX i).symm, φ.symm.comm⟩ := rfl

@[simp] lemma symm_σ (φ : A.Isotopism B) : φ.symm.σ = φ.σ.symm := rfl

@[simp] lemma symm_σX (φ : A.Isotopism B) (i : Fin (q + 2)) : φ.symm.σX i = (φ.σX i).symm := rfl

@[simp] lemma symm_symm (φ : A.Isotopism B) : φ.symm.symm = φ := rfl

/-- Composition of isotopisms in diagram order (`(φ.trans ψ).σ s = ψ.σ (φ.σ s)`). -/
def trans (φ : A.Isotopism B) (ψ : B.Isotopism C) : A.Isotopism C :=
  ⟨φ.σ.trans ψ.σ, fun i ↦ (φ.σX i).trans (ψ.σX i), fun i s ↦ by simp [ψ.comm, φ.comm]⟩

lemma trans_def (φ : A.Isotopism B) (ψ : B.Isotopism C) :
    φ.trans ψ = ⟨φ.σ.trans ψ.σ, fun i ↦ (φ.σX i).trans (ψ.σX i), (φ.trans ψ).comm⟩ := rfl

@[simp] lemma trans_σ (φ : A.Isotopism B) (ψ : B.Isotopism C) :
    (φ.trans ψ).σ = φ.σ.trans ψ.σ := rfl

@[simp] lemma trans_σX (φ : A.Isotopism B) (ψ : B.Isotopism C) (i : Fin (q + 2)) :
    (φ.trans ψ).σX i = (φ.σX i).trans (ψ.σX i) := rfl

/-- An isotopism `φ : A.Isotopism B` is uniquely determined by `φ.σ` (for all `n : ℕ`). -/
theorem ext_σ {φ ψ : A.Isotopism B} (h : φ.σ = ψ.σ) : φ = ψ :=
  Isotopism.ext h <| funext fun i ↦ Equiv.ext fun x ↦ by
    obtain ⟨s₀, rfl⟩ := A.π_surjective i x; rw [← φ.comm, h, ψ.comm]

/-- An isotopism `φ : A.Isotopism B` is uniquely determined by `φ.σX i` and `φ.σX j` (`i ≠ j`). -/
theorem ext_pair {φ ψ : A.Isotopism B} {i j : Fin (q + 2)} (hij : i ≠ j) (hi : φ.σX i = ψ.σX i)
    (hj : φ.σX j = ψ.σX j) : φ = ψ := by
  apply ext_σ; ext s; apply (B.pair_bijective hij).injective; dsimp only
  rw [φ.comm, φ.comm, ψ.comm, ψ.comm, hi, hj]

end Isotopism

/-- Two orthogonal arrays `A` and `B` are isotopic when `A.Isotopism B` is nonempty. -/
def Isotopic (A : OrthogonalArray2.{u} q n) (B : OrthogonalArray2.{v} q n) : Prop :=
  Nonempty (A.Isotopism B)

lemma isotopic_def (A : OrthogonalArray2.{u} q n) (B : OrthogonalArray2.{v} q n) :
    A.Isotopic B = Nonempty (A.Isotopism B) := rfl

@[simp, grind =] lemma isotopic_iff {A : OrthogonalArray2.{u} q n} {B : OrthogonalArray2.{v} q n} :
    A.Isotopic B ↔ Nonempty (A.Isotopism B) := Iff.rfl

/-- Isotopy of orthogonal arrays is reflexive. -/
theorem Isotopic.refl (A : OrthogonalArray2.{u} q n) : A.Isotopic A :=
  ⟨OrthogonalArray2.Isotopism.refl A⟩

/-- Isotopy of orthogonal arrays is symmetric. -/
theorem Isotopic.symm {A : OrthogonalArray2.{u} q n} {B : OrthogonalArray2.{v} q n}
    (h : A.Isotopic B) : B.Isotopic A := h.map OrthogonalArray2.Isotopism.symm

/-- Isotopy of orthogonal arrays is transitive. -/
theorem Isotopic.trans {A : OrthogonalArray2.{u} q n} {B : OrthogonalArray2.{v} q n}
    {C : OrthogonalArray2.{w} q n} (hAB : A.Isotopic B) (hBC : B.Isotopic C) : A.Isotopic C :=
  Nonempty.map2 OrthogonalArray2.Isotopism.trans hAB hBC

/-- `OrthogonalArray2.Isotopic` is an equivalence relation on `OrthogonalArray2.{u} q n`. -/
theorem isotopic_equivalence (q n : ℕ) :
    Equivalence (OrthogonalArray2.Isotopic.{u, u} (q := q) (n := n)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- The setoid of `OrthogonalArray2.{u} q n` up to isotopy. -/
def isotopicSetoid (q n : ℕ) : Setoid (OrthogonalArray2.{u} q n) :=
  ⟨OrthogonalArray2.Isotopic, OrthogonalArray2.isotopic_equivalence q n⟩

/-- The autotopy subgroup of `A : OrthogonalArray2 q n` inside `∀ i, Equiv.Perm (A.X i)`,
consisting of coordinate permutation tuples preserving `Set.range A.tupleEmbed`. -/
def Autotopy (A : OrthogonalArray2.{u} q n) : Subgroup (∀ i : Fin (q + 2), Equiv.Perm (A.X i)) where
  carrier := {σ | (fun t i ↦ σ i (t i)) '' Set.range A.tupleEmbed = Set.range A.tupleEmbed}
  one_mem' := Set.image_id _
  mul_mem' {σ τ} hσ hτ := by
    change ((fun t i ↦ σ i (t i)) ∘ (fun t i ↦ τ i (t i))) '' Set.range A.tupleEmbed = _
    rw [Set.image_comp, hτ, hσ]
  inv_mem' {σ} hσ := by
    let F : Equiv.Perm (∀ i : Fin (q + 2), A.X i) := Equiv.piCongrRight σ
    have hF : ⇑F '' Set.range A.tupleEmbed = Set.range A.tupleEmbed := hσ
    change ⇑F.symm '' Set.range A.tupleEmbed = Set.range A.tupleEmbed
    calc
      ⇑F.symm '' Set.range A.tupleEmbed = ⇑F.symm '' (⇑F '' Set.range A.tupleEmbed) := by rw [hF]
      _ = Set.range A.tupleEmbed := F.symm_image_image _

lemma autotopy_def (A : OrthogonalArray2.{u} q n) :
    (A.Autotopy : Set (∀ i : Fin (q + 2), Equiv.Perm (A.X i))) =
      {σ | (fun t i ↦ σ i (t i)) '' Set.range A.tupleEmbed = Set.range A.tupleEmbed} := rfl

/-- `σ ∈ A.Autotopy` iff every run `s : A.S` maps coordinatewise to some run `s' : A.S`. -/
theorem mem_autotopy_iff {A : OrthogonalArray2.{u} q n}
    {σ : ∀ i : Fin (q + 2), Equiv.Perm (A.X i)} :
    σ ∈ A.Autotopy ↔ ∀ s : A.S, ∃ s' : A.S, ∀ i : Fin (q + 2), σ i (A.π i s) = A.π i s' := by
  change (fun t i ↦ σ i (t i)) '' Set.range A.tupleEmbed = Set.range A.tupleEmbed ↔ _
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (fun i ↦ σ i (A.tupleEmbed s i)) ∈ Set.range A.tupleEmbed := by
      rw [← h]; exact ⟨A.tupleEmbed s, ⟨s, rfl⟩, rfl⟩
    obtain ⟨s', hs'⟩ := hmem
    exact ⟨s', fun i ↦ (congrFun hs' i).symm⟩
  · let f : A.S → A.S := fun s ↦ (h s).choose
    have hf : ∀ s i, σ i (A.π i s) = A.π i (f s) := fun s ↦ (h s).choose_spec
    have hf_inj : Function.Injective f := fun s₁ s₂ heq ↦ A.tupleEmbed_injective <| funext fun i ↦
      (σ i).injective (by change σ i (A.π i s₁) = σ i (A.π i s₂); rw [hf s₁ i, hf s₂ i, heq])
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨f s, funext fun i ↦ (hf s i).symm⟩
    · rintro _ ⟨s', rfl⟩
      obtain ⟨s, rfl⟩ := Finite.surjective_of_injective hf_inj s'
      exact ⟨A.tupleEmbed s, ⟨s, rfl⟩, funext fun i ↦ hf s i⟩

section Action

variable (A : OrthogonalArray2.{u} q n)

/-- Canonical left action of `A.Autotopy` on `A.S` induced by `A.tupleEmbed_injective`. -/
noncomputable instance instMulActionAutotopyS : MulAction A.Autotopy A.S where
  smul g s := (mem_autotopy_iff.mp g.2 s).choose
  one_smul s := A.tupleEmbed_injective <| funext fun i ↦
    ((mem_autotopy_iff.mp (1 : A.Autotopy).2 s).choose_spec i).symm
  mul_smul g₁ g₂ s := A.tupleEmbed_injective <| funext fun i ↦ by
    have h12 := ((mem_autotopy_iff.mp (g₁ * g₂).2 s).choose_spec i).symm
    have h2 := ((mem_autotopy_iff.mp g₂.2 s).choose_spec i).symm
    have h1 := ((mem_autotopy_iff.mp g₁.2 (mem_autotopy_iff.mp g₂.2 s).choose).choose_spec i).symm
    exact h12.trans ((congrArg (g₁.1 i) h2.symm).trans h1.symm)

/-- Equivariance of every projection `A.π i` under the left action of `A.Autotopy` on `A.S`. -/
@[simp, grind =] theorem π_smul (g : A.Autotopy) (s : A.S) (i : Fin (q + 2)) :
    A.π i (g • s) = (g : ∀ k, Equiv.Perm (A.X k)) i (A.π i s) :=
  ((mem_autotopy_iff.mp g.2 s).choose_spec i).symm

/-- Equivariance of `A.tupleEmbed` under the left action of `A.Autotopy` on `A.S`. -/
@[grind =] lemma tupleEmbed_smul (g : A.Autotopy) (s : A.S) (i : Fin (q + 2)) :
    A.tupleEmbed (g • s) i = (g : ∀ k, Equiv.Perm (A.X k)) i (A.tupleEmbed s i) := A.π_smul g s i

/-- Canonical equivalence between `A.Autotopy` and self-isotopisms `A.Isotopism A`
(sending `g₁ * g₂` to `(e g₂).trans (e g₁)` since `Isotopism.trans` uses diagram order). -/
noncomputable def autotopyEquivSelfIsotopism : A.Autotopy ≃ A.Isotopism A where
  toFun g := ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩,
    fun i ↦ (g : ∀ k, Equiv.Perm (A.X k)) i, fun i s ↦ A.π_smul g s i⟩
  invFun φ := ⟨φ.σX, mem_autotopy_iff.mpr fun s ↦ ⟨φ.σ s, fun i ↦ (φ.comm i s).symm⟩⟩
  left_inv _ := by ext; rfl
  right_inv _ := OrthogonalArray2.Isotopism.ext_pair fin_zero_ne_one rfl rfl

@[simp] lemma autotopyEquivSelfIsotopism_σX (g : A.Autotopy) (i : Fin (q + 2)) :
    (A.autotopyEquivSelfIsotopism g).σX i = (g : ∀ k, Equiv.Perm (A.X k)) i := rfl

@[simp, grind =] lemma autotopyEquivSelfIsotopism_σ_apply (g : A.Autotopy) (s : A.S) :
    (A.autotopyEquivSelfIsotopism g).σ s = g • s := rfl

@[simp] lemma autotopyEquivSelfIsotopism_symm_coe (φ : A.Isotopism A) (i : Fin (q + 2)) :
    ((A.autotopyEquivSelfIsotopism.symm φ : A.Autotopy) : ∀ k, Equiv.Perm (A.X k)) i = φ.σX i := rfl

@[simp, grind =] lemma autotopyEquivSelfIsotopism_symm_smul (φ : A.Isotopism A) (s : A.S) :
    A.autotopyEquivSelfIsotopism.symm φ • s = φ.σ s :=
  Equiv.congr_fun (congrArg Isotopism.σ (A.autotopyEquivSelfIsotopism.apply_symm_apply φ)) s

@[simp] lemma autotopyEquivSelfIsotopism_one :
    A.autotopyEquivSelfIsotopism 1 = OrthogonalArray2.Isotopism.refl A :=
  OrthogonalArray2.Isotopism.ext_pair fin_zero_ne_one rfl rfl

/-- Multiplication in `A.Autotopy` corresponds to reversed `Isotopism.trans` composition. -/
theorem autotopyEquivSelfIsotopism_mul (g₁ g₂ : A.Autotopy) :
    A.autotopyEquivSelfIsotopism (g₁ * g₂) =
      (A.autotopyEquivSelfIsotopism g₂).trans (A.autotopyEquivSelfIsotopism g₁) :=
  OrthogonalArray2.Isotopism.ext_pair fin_zero_ne_one (by ext; rfl) (by ext; rfl)

/-- Restricting elements of `A.Autotopy` to any distinct pair `i ≠ j` is injective. -/
theorem pair_restrict_injective {i j : Fin (q + 2)} (hij : i ≠ j) :
    Function.Injective (fun g : A.Autotopy ↦
      ((g : ∀ k, Equiv.Perm (A.X k)) i, (g : ∀ k, Equiv.Perm (A.X k)) j)) := fun _ _ h ↦
  A.autotopyEquivSelfIsotopism.injective
    (OrthogonalArray2.Isotopism.ext_pair hij (Prod.mk.inj h).1 (Prod.mk.inj h).2)

end Action

namespace Isotopism

variable {A : OrthogonalArray2.{u} q n} {B : OrthogonalArray2.{v} q n} (φ : A.Isotopism B)

/-- Group isomorphism `A.Autotopy ≃* B.Autotopy` induced by conjugating along `φ`. -/
noncomputable def autotopyMulEquiv : A.Autotopy ≃* B.Autotopy where
  toFun g := ⟨fun i ↦ (φ.σX i).symm.trans ((g.1 i).trans (φ.σX i)),
    mem_autotopy_iff.mpr fun b ↦ ⟨φ.σ (g • φ.σ.symm b), fun i ↦ by
      have hb : (φ.σX i).symm (B.π i b) = A.π i (φ.σ.symm b) := (φ.symm.comm i b).symm
      change φ.σX i (g.1 i ((φ.σX i).symm (B.π i b))) = B.π i (φ.σ (g • φ.σ.symm b))
      rw [hb, ← A.π_smul, ← φ.comm]⟩⟩
  invFun h := ⟨fun i ↦ (φ.σX i).trans ((h.1 i).trans (φ.σX i).symm),
    mem_autotopy_iff.mpr fun a ↦ ⟨φ.σ.symm (h • φ.σ a), fun i ↦ by
      have ha : φ.σX i (A.π i a) = B.π i (φ.σ a) := (φ.comm i a).symm
      change (φ.σX i).symm (h.1 i (φ.σX i (A.π i a))) = A.π i (φ.σ.symm (h • φ.σ a))
      rw [ha, ← B.π_smul]; exact (φ.symm.comm i (h • φ.σ a)).symm⟩⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' g₁ g₂ := by
    ext i y
    change φ.σX i (g₁.1 i (g₂.1 i ((φ.σX i).symm y))) =
      φ.σX i (g₁.1 i ((φ.σX i).symm (φ.σX i (g₂.1 i ((φ.σX i).symm y)))))
    rw [(φ.σX i).symm_apply_apply]

@[simp, grind =] lemma autotopyMulEquiv_apply (g : A.Autotopy) (i : Fin (q + 2)) (y : B.X i) :
    (φ.autotopyMulEquiv g : ∀ k, Equiv.Perm (B.X k)) i y =
      φ.σX i ((g : ∀ k, Equiv.Perm (A.X k)) i ((φ.σX i).symm y)) := rfl

@[simp] lemma autotopyMulEquiv_symm : φ.autotopyMulEquiv.symm = φ.symm.autotopyMulEquiv :=
  MulEquiv.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ Equiv.ext fun _ ↦ rfl

/-- Intertwining of `φ.σX i` with the coordinate actions of `A.Autotopy` and `B.Autotopy`. -/
@[grind =] theorem σX_autotopy_apply (g : A.Autotopy) (i : Fin (q + 2)) (x : A.X i) :
    (φ.autotopyMulEquiv g : ∀ k, Equiv.Perm (B.X k)) i (φ.σX i x) =
      φ.σX i ((g : ∀ k, Equiv.Perm (A.X k)) i x) := by
  rw [autotopyMulEquiv_apply, (φ.σX i).symm_apply_apply]

/-- Equivariance `φ.σ (g • s) = φ.autotopyMulEquiv g • φ.σ s` on runs. -/
@[simp, grind =] theorem σ_smul (g : A.Autotopy) (s : A.S) :
    φ.σ (g • s) = φ.autotopyMulEquiv g • φ.σ s := by
  apply B.tupleEmbed_injective; ext i
  change B.π i (φ.σ (g • s)) = B.π i (φ.autotopyMulEquiv g • φ.σ s)
  rw [φ.comm, A.π_smul, B.π_smul, φ.comm, φ.σX_autotopy_apply]

end Isotopism

end IsotopismAndAutotopy

end OrthogonalArray2

/-! ### Heterogeneous and homogeneous MOLS bridges with `OrthogonalArray2` -/

section MOLSBridges

/-- A heterogeneous family of `q` mutually orthogonal Latin squares of order `n` on finite row,
column, and symbol types `R`, `C`, `Sym k` of cardinality `n`. -/
structure HetMOLS (q n : ℕ) where
  /-- Row index type of cardinality `n`. -/
  R : Type u
  /-- Column index type of cardinality `n`. -/
  C : Type u
  /-- Symbol alphabet of the `k`-th Latin square. -/
  Sym : Fin q → Type u
  /-- Underlying entry map `R → C → Sym k` of the `k`-th square. -/
  L : ∀ k : Fin q, R → C → Sym k
  /-- Finiteness of the row index type. -/
  finite_row : Finite R
  /-- Finiteness of the column index type. -/
  finite_col : Finite C
  /-- Finiteness of every symbol alphabet. -/
  finite_sym : ∀ k : Fin q, Finite (Sym k)
  /-- The row index type has cardinality `n`. -/
  card_row : Nat.card R = n
  /-- The column index type has cardinality `n`. -/
  card_col : Nat.card C = n
  /-- Every symbol alphabet has cardinality `n`. -/
  card_sym : ∀ k : Fin q, Nat.card (Sym k) = n
  /-- Every row of every square `L k` is a bijection `C → Sym k`. -/
  row_bijective : ∀ (k : Fin q) (r : R), Function.Bijective (L k r)
  /-- Every column of every square `L k` is a bijection `R → Sym k`. -/
  col_bijective : ∀ (k : Fin q) (c : C), Function.Bijective (fun r ↦ L k r c)
  /-- Every distinct pair of squares `L k` and `L l` (`k ≠ l`) is orthogonal. -/
  orthogonal : ∀ ⦃k l : Fin q⦄, k ≠ l →
    Function.Bijective (fun p : R × C ↦ (L k p.1 p.2, L l p.1 p.2))

namespace HetMOLS

variable {q n : ℕ}

/-- Finiteness instance for `M.R`. -/
instance instFiniteRow (M : HetMOLS.{u} q n) : Finite M.R := M.finite_row

/-- Finiteness instance for `M.C`. -/
instance instFiniteCol (M : HetMOLS.{u} q n) : Finite M.C := M.finite_col

/-- Finiteness instance for `M.Sym k`. -/
instance instFiniteSym (M : HetMOLS.{u} q n) (k : Fin q) : Finite (M.Sym k) := M.finite_sym k

/-- An isotopism between heterogeneous MOLS families `M₁` and `M₂`. -/
@[ext]
structure Isotopism (M₁ : HetMOLS.{u} q n) (M₂ : HetMOLS.{v} q n) where
  /-- Bijection between row index sets. -/
  rowEquiv : M₁.R ≃ M₂.R
  /-- Bijection between column index sets. -/
  colEquiv : M₁.C ≃ M₂.C
  /-- Bijections between corresponding symbol alphabets. -/
  symEquiv : ∀ k : Fin q, M₁.Sym k ≃ M₂.Sym k
  /-- Compatibility `symEquiv k (M₁.L k r c) = M₂.L k (rowEquiv r) (colEquiv c)`. -/
  map_apply : ∀ (k : Fin q) (r : M₁.R) (c : M₁.C),
    symEquiv k (M₁.L k r c) = M₂.L k (rowEquiv r) (colEquiv c)

namespace Isotopism
/-- Identity isotopism of a heterogeneous MOLS family. -/
def refl (M : HetMOLS.{u} q n) : M.Isotopism M :=
  ⟨Equiv.refl M.R, Equiv.refl M.C, fun _ ↦ Equiv.refl _, fun _ _ _ ↦ rfl⟩

/-- Inverse of an isotopism of heterogeneous MOLS families. -/
def symm {M₁ : HetMOLS.{u} q n} {M₂ : HetMOLS.{v} q n} (φ : M₁.Isotopism M₂) : M₂.Isotopism M₁ :=
  ⟨φ.rowEquiv.symm, φ.colEquiv.symm, fun k ↦ (φ.symEquiv k).symm, fun k r c ↦ by
    rw [Equiv.symm_apply_eq, φ.map_apply, φ.rowEquiv.apply_symm_apply, φ.colEquiv.apply_symm_apply]⟩

/-- Composition of isotopisms of heterogeneous MOLS families in diagram order. -/
def trans {M₁ : HetMOLS.{u} q n} {M₂ : HetMOLS.{v} q n} {M₃ : HetMOLS.{w} q n}
    (φ : M₁.Isotopism M₂) (ψ : M₂.Isotopism M₃) : M₁.Isotopism M₃ :=
  ⟨φ.rowEquiv.trans ψ.rowEquiv, φ.colEquiv.trans ψ.colEquiv,
    fun k ↦ (φ.symEquiv k).trans (ψ.symEquiv k), fun k r c ↦ by simp [φ.map_apply, ψ.map_apply]⟩
end Isotopism

/-- Two heterogeneous MOLS families `M₁` and `M₂` are isotopic when `M₁.Isotopism M₂` is
nonempty. -/
def Isotopic (M₁ : HetMOLS.{u} q n) (M₂ : HetMOLS.{v} q n) : Prop := Nonempty (M₁.Isotopism M₂)

lemma isotopic_def (M₁ : HetMOLS.{u} q n) (M₂ : HetMOLS.{v} q n) :
    M₁.Isotopic M₂ = Nonempty (M₁.Isotopism M₂) := rfl

@[simp, grind =] lemma isotopic_iff {M₁ : HetMOLS.{u} q n} {M₂ : HetMOLS.{v} q n} :
    M₁.Isotopic M₂ ↔ Nonempty (M₁.Isotopism M₂) := Iff.rfl

/-- `HetMOLS.Isotopic` is reflexive. -/
theorem Isotopic.refl (M : HetMOLS.{u} q n) : M.Isotopic M := ⟨HetMOLS.Isotopism.refl M⟩

/-- `HetMOLS.Isotopic` is symmetric. -/
theorem Isotopic.symm {M₁ : HetMOLS.{u} q n} {M₂ : HetMOLS.{v} q n} (h : M₁.Isotopic M₂) :
    M₂.Isotopic M₁ := h.map HetMOLS.Isotopism.symm

/-- `HetMOLS.Isotopic` is transitive. -/
theorem Isotopic.trans {M₁ : HetMOLS.{u} q n} {M₂ : HetMOLS.{v} q n} {M₃ : HetMOLS.{w} q n}
    (h₁₂ : M₁.Isotopic M₂) (h₂₃ : M₂.Isotopic M₃) : M₁.Isotopic M₃ :=
  Nonempty.map2 HetMOLS.Isotopism.trans h₁₂ h₂₃

/-- `HetMOLS.Isotopic` is an equivalence relation on `HetMOLS.{u} q n`. -/
theorem isotopic_equivalence (q n : ℕ) : Equivalence (HetMOLS.Isotopic.{u, u} (q := q) (n := n)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- The setoid of `HetMOLS.{u} q n` up to isotopy. -/
def isotopicSetoid (q n : ℕ) : Setoid (HetMOLS.{u} q n) :=
  ⟨HetMOLS.Isotopic, HetMOLS.isotopic_equivalence q n⟩

/-- Coordinate level family `(R, C, Sym 0, ..., Sym (q - 1))` of `M : HetMOLS q n`. -/
def levelType (M : HetMOLS.{u} q n) : Fin (q + 2) → Type u
  | ⟨0, _⟩ => M.R | ⟨1, _⟩ => M.C | ⟨k + 2, hk⟩ => M.Sym ⟨k, Nat.lt_of_add_lt_add_right hk⟩

/-- Coordinate projection family on `M.R × M.C` associated to `M : HetMOLS q n`. -/
def levelProj (M : HetMOLS.{u} q n) : ∀ i : Fin (q + 2), (M.R × M.C) → M.levelType i
  | ⟨0, _⟩, p => p.1 | ⟨1, _⟩, p => p.2
  | ⟨k + 2, hk⟩, p => M.L ⟨k, Nat.lt_of_add_lt_add_right hk⟩ p.1 p.2

private lemma bijective_levelProj_lt (M : HetMOLS.{u} q n) {i j : Fin (q + 2)} (hlt : i < j) :
    Function.Bijective (fun p : M.R × M.C ↦ (M.levelProj i p, M.levelProj j p)) := by
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; change iv < jv at hlt
  match iv, jv with
  | 0, 0 | 1, 0 | 1, 1 | _ + 2, 0 | _ + 2, 1 => omega
  | 0, 1 => exact Function.bijective_id
  | 0, k + 2 =>
    let idx : Fin q := ⟨k, Nat.lt_of_add_lt_add_right hj⟩
    let rowEq := fun r ↦ Equiv.ofBijective (M.L idx r) (M.row_bijective idx r)
    exact Function.bijective_iff_has_inverse.mpr ⟨fun u ↦ (u.1, (rowEq u.1).symm u.2),
      fun ⟨r, c⟩ ↦ Prod.ext rfl ((rowEq r).symm_apply_apply c),
      fun ⟨r, s⟩ ↦ Prod.ext rfl ((rowEq r).apply_symm_apply s)⟩
  | 1, k + 2 =>
    let idx : Fin q := ⟨k, Nat.lt_of_add_lt_add_right hj⟩
    let colEq := fun c ↦ Equiv.ofBijective (fun r ↦ M.L idx r c) (M.col_bijective idx c)
    exact Function.bijective_iff_has_inverse.mpr ⟨fun u ↦ ((colEq u.1).symm u.2, u.1),
      fun ⟨r, c⟩ ↦ Prod.ext ((colEq c).symm_apply_apply r) rfl,
      fun ⟨c, s⟩ ↦ Prod.ext rfl ((colEq c).apply_symm_apply s)⟩
  | k + 2, l + 2 =>
    exact M.orthogonal fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

/-- Convert `M : HetMOLS q n` into `M.toOA : OrthogonalArray2 q n` on `S = M.R × M.C`. -/
def toOA (M : HetMOLS.{u} q n) : OrthogonalArray2.{u} q n where
  S := M.R × M.C
  X := M.levelType
  π := M.levelProj
  finite_level
    | ⟨0, _⟩ => M.finite_row | ⟨1, _⟩ => M.finite_col
    | ⟨k + 2, hk⟩ => M.finite_sym ⟨k, Nat.lt_of_add_lt_add_right hk⟩
  card_level
    | ⟨0, _⟩ => M.card_row | ⟨1, _⟩ => M.card_col
    | ⟨k + 2, hk⟩ => M.card_sym ⟨k, Nat.lt_of_add_lt_add_right hk⟩
  pair_bijective {i j} hij := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact M.bijective_levelProj_lt hlt
    · exact (hij rfl).elim
    · exact (Equiv.prodComm _ _).bijective.comp (M.bijective_levelProj_lt hgt)

@[simp, grind =] lemma toOA_π_zero (M : HetMOLS.{u} q n) (p : M.R × M.C) : M.toOA.π 0 p = p.1 := rfl

@[simp, grind =] lemma toOA_π_one (M : HetMOLS.{u} q n) (p : M.R × M.C) :
    M.toOA.π 1 p = p.2 := rfl

@[simp, grind =] lemma toOA_π_addNat (M : HetMOLS.{u} q n) (k : Fin q) (p : M.R × M.C) :
    M.toOA.π (k.addNat 2) p = M.L k p.1 p.2 := rfl

/-- Bundle a homogeneous mutually orthogonal family `L : Fin q → LatinSquare α` as `HetMOLS q n`. -/
def ofMOLS {α : Type u} [Finite α] (hcard : Nat.card α = n) (L : Fin q → LatinSquare α)
    (hL : AreMutuallyOrthogonal L) : HetMOLS.{u} q n :=
  ⟨α, α, fun _ ↦ α, fun k ↦ L k, inferInstance, inferInstance, fun _ ↦ inferInstance,
    hcard, hcard, fun _ ↦ hcard, fun k ↦ (L k).row_bijective, fun k ↦ (L k).col_bijective,
    fun {_ _} hkl ↦ hL hkl⟩

end HetMOLS

namespace OrthogonalArray2

section Bridges

variable {q n : ℕ} (A : OrthogonalArray2.{u} q n)

/-- Extract a heterogeneous `q`-MOLS family `A.toHetMOLS : HetMOLS q n` directly from `A`. -/
noncomputable def toHetMOLS : HetMOLS.{u} q n where
  R := A.X 0
  C := A.X ⟨1, by omega⟩
  Sym k := A.X (k.addNat 2)
  L k r c := A.π (k.addNat 2)
    ((A.pairEquiv (i := 0) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by simp))).symm (r, c))
  finite_row := A.finite_level _
  finite_col := A.finite_level _
  finite_sym k := A.finite_level (k.addNat 2)
  card_row := A.card_level _
  card_col := A.card_level _
  card_sym k := A.card_level (k.addNat 2)
  row_bijective k r := by
    exact bijective_π_pairEquiv_symm_right A (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)) r
  col_bijective k c := by
    exact bijective_π_pairEquiv_symm_left A (i := 0) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by dsimp only [Fin.val_addNat]; omega)) c
  orthogonal {k l} hkl :=
    ((A.pairEquiv (i := 0) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by simp))).symm.trans
      (A.pairEquiv fun h ↦ hkl (Fin.ext (by simpa using congrArg Fin.val h)))).bijective

/-- `toHetMOLS` is a strict left inverse to `HetMOLS.toOA`. -/
@[simp] theorem toHetMOLS_toOA (M : HetMOLS.{u} q n) : M.toOA.toHetMOLS = M := by
  rcases M with ⟨R, C, Sym, L, fr, fc, fs, cr, cc, cs, rb, cb, orth⟩
  dsimp only [HetMOLS.toOA, HetMOLS.levelType, toHetMOLS]; congr; funext k r c
  have hsymm : ((HetMOLS.toOA ⟨R, C, Sym, L, fr, fc, fs, cr, cc, cs, rb, cb, orth⟩).pairEquiv
      (i := 0) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by simp))).symm (r, c) = (r, c) :=
    ((HetMOLS.toOA ⟨R, C, Sym, L, fr, fc, fs, cr, cc, cs, rb, cb, orth⟩).pairEquiv _).injective
      (by rw [Equiv.apply_symm_apply]; rfl)
  exact congrArg₂ (L k) (congrArg Prod.fst hsymm) (congrArg Prod.snd hsymm)

/-- Canonical isotopism from `A.toHetMOLS.toOA` to `A`. -/
noncomputable def isotopismToHetMOLS : A.toHetMOLS.toOA.Isotopism A where
  σ := (A.pairEquiv (i := 0) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by simp))).symm
  σX | ⟨0, _⟩ => Equiv.refl _ | ⟨1, _⟩ => Equiv.refl _ | ⟨_ + 2, _⟩ => Equiv.refl _
  comm
    | ⟨0, _⟩, p => A.π_fst_pairEquiv_symm _ p
    | ⟨1, _⟩, p => A.π_snd_pairEquiv_symm _ p
    | ⟨_ + 2, _⟩, _ => rfl

/-- Every `OrthogonalArray2 q n` is canonically isotopic to `A.toHetMOLS.toOA`. -/
theorem isotopic_toHetMOLS_toOA : A.toHetMOLS.toOA.Isotopic A := ⟨A.isotopismToHetMOLS⟩

end Bridges

section OfMOLS
variable {α : Type u} [Finite α] {q n : ℕ} (hcard : Nat.card α = n)
  (L : Fin q → LatinSquare α) (hL : AreMutuallyOrthogonal L)
/-- Construct `OrthogonalArray2 q n` on `S = α × α` with constant levels `X i = α` from a
mutually orthogonal family `L : Fin q → LatinSquare α` on a finite carrier `α` of card `n`. -/
def ofMOLS : OrthogonalArray2.{u} q n where
  S := α × α
  X _ := α
  π
    | ⟨0, _⟩, p => p.1 | ⟨1, _⟩, p => p.2
    | ⟨k + 2, hk⟩, p => L ⟨k, Nat.lt_of_add_lt_add_right hk⟩ p.1 p.2
  finite_level _ := inferInstance
  card_level _ := hcard
  pair_bijective {i j} hij := by
    rcases i with ⟨_ | _ | _, _⟩ <;> rcases j with ⟨_ | _ | _, _⟩ <;>
      exact (HetMOLS.ofMOLS hcard L hL).toOA.pair_bijective hij

lemma ofMOLS_def : ofMOLS hcard L hL = ⟨α × α, fun _ ↦ α, (ofMOLS hcard L hL).π,
    fun _ ↦ inferInstance, fun _ ↦ hcard, (ofMOLS hcard L hL).pair_bijective⟩ := rfl

@[simp, grind =] lemma ofMOLS_π_zero (p : α × α) : (ofMOLS hcard L hL).π 0 p = p.1 := rfl

@[simp, grind =] lemma ofMOLS_π_one (p : α × α) :
    (ofMOLS hcard L hL).π 1 p = p.2 := by rw [fin_one_eq_mk]; rfl

@[simp, grind =] lemma ofMOLS_π_addNat (k : Fin q) (p : α × α) :
    (ofMOLS hcard L hL).π (k.addNat 2) p = L k p.1 p.2 := rfl
end OfMOLS

section ToMOLS
variable {q n : ℕ} (A : OrthogonalArray2.{u} q n)

/-- Extract `Fin q → LatinSquare α` from `A` along enumerations `φ : ∀ i, α ≃ A.X i`. -/
noncomputable def toMOLS {α : Type*} (φ : ∀ i : Fin (q + 2), α ≃ A.X i) (k : Fin q) :
    LatinSquare α where
  toFun x y := (φ (k.addNat 2)).symm
    (A.π (k.addNat 2) ((A.pairEquiv fin_zero_ne_one).symm (φ 0 x, φ 1 y)))
  row_bijective x := by
    exact (φ (k.addNat 2)).symm.bijective.comp <|
      (bijective_π_pairEquiv_symm_right A fin_zero_ne_one (Fin.ne_of_val_ne (by simp))
        (φ 0 x)).comp (φ 1).bijective
  col_bijective y := by
    exact (φ (k.addNat 2)).symm.bijective.comp <|
      (bijective_π_pairEquiv_symm_left A fin_zero_ne_one
        (Fin.ne_of_val_ne (by rw [fin_one_eq_mk]; dsimp only [Fin.val_addNat]; omega))
        (φ 1 y)).comp (φ 0).bijective

lemma toMOLS_def {α : Type*} (φ : ∀ i : Fin (q + 2), α ≃ A.X i) (k : Fin q) :
    A.toMOLS φ k = ⟨fun x y ↦ (φ (k.addNat 2)).symm
      (A.π (k.addNat 2) ((A.pairEquiv fin_zero_ne_one).symm (φ 0 x, φ 1 y))),
      (A.toMOLS φ k).row_bijective, (A.toMOLS φ k).col_bijective⟩ := rfl

@[simp, grind =] lemma toMOLS_apply {α : Type*} (φ : ∀ i : Fin (q + 2), α ≃ A.X i) (k : Fin q)
    (x y : α) : A.toMOLS φ k x y = (φ (k.addNat 2)).symm
      (A.π (k.addNat 2) ((A.pairEquiv fin_zero_ne_one).symm (φ 0 x, φ 1 y))) := rfl

/-- The Latin squares `A.toMOLS φ : Fin q → LatinSquare α` are mutually orthogonal. -/
theorem areMutuallyOrthogonal_toMOLS {α : Type*} (φ : ∀ i : Fin (q + 2), α ≃ A.X i) :
    AreMutuallyOrthogonal (A.toMOLS φ) := fun k l hkl ↦
  ((((φ 0).prodCongr (φ 1)).trans (A.pairEquiv fin_zero_ne_one).symm).trans
    ((A.pairEquiv fun h ↦ hkl (Fin.ext (by simpa using congrArg Fin.val h))).trans
      ((φ (k.addNat 2)).symm.prodCongr (φ (l.addNat 2)).symm))).bijective

/-- Reconstructing `ofMOLS` from `A.toMOLS φ` yields an orthogonal array isotopic to `A` via `φ`. -/
noncomputable def isotopismOfMOLSToMOLS {α : Type u} [Finite α] (hcard : Nat.card α = n)
    (φ : ∀ i : Fin (q + 2), α ≃ A.X i) :
    (ofMOLS hcard (A.toMOLS φ) (A.areMutuallyOrthogonal_toMOLS φ)).Isotopism A where
  σ := ((φ 0).prodCongr (φ 1)).trans (A.pairEquiv fin_zero_ne_one).symm
  σX := φ
  comm
    | ⟨0, _⟩, p => A.π_fst_pairEquiv_symm fin_zero_ne_one (φ 0 p.1, φ 1 p.2)
    | ⟨1, hi⟩, p => by
      rw [(show (⟨1, hi⟩ : Fin (q + 2)) = 1 from (fin_one_eq_mk q).symm)]
      exact A.π_snd_pairEquiv_symm fin_zero_ne_one (φ 0 p.1, φ 1 p.2)
    | ⟨k + 2, hi⟩, p => by
      let idx : Fin q := ⟨k, Nat.lt_of_add_lt_add_right hi⟩
      change A.π (idx.addNat 2) ((A.pairEquiv fin_zero_ne_one).symm (φ 0 p.1, φ 1 p.2)) =
        φ (idx.addNat 2) (A.toMOLS φ idx p.1 p.2)
      rw [toMOLS_apply, (φ (idx.addNat 2)).apply_symm_apply]

/-- `ofMOLS` applied to `A.toMOLS φ` is isotopic to `A`. -/
theorem isotopic_ofMOLS_toMOLS {α : Type u} [Finite α] (hcard : Nat.card α = n)
    (φ : ∀ i : Fin (q + 2), α ≃ A.X i) :
    (ofMOLS hcard (A.toMOLS φ) (A.areMutuallyOrthogonal_toMOLS φ)).Isotopic A :=
  ⟨A.isotopismOfMOLSToMOLS hcard φ⟩

/-- Extracting `toMOLS` from `ofMOLS hcard L hL` along identity enumerations recovers `L`. -/
@[simp] theorem toMOLS_ofMOLS_refl {α : Type u} [Finite α] (hcard : Nat.card α = n)
    (L : Fin q → LatinSquare α) (hL : AreMutuallyOrthogonal L) :
    (ofMOLS hcard L hL).toMOLS (fun _ ↦ Equiv.refl α) = L := by
  funext k; apply LatinSquare.ext; intro x y
  have hsymm : ((ofMOLS hcard L hL).pairEquiv fin_zero_ne_one).symm (x, y) = (x, y) :=
    ((ofMOLS hcard L hL).pairEquiv fin_zero_ne_one).injective
      (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (ofMOLS_π_one hcard L hL (x, y)).symm)
  exact congrArg ((ofMOLS hcard L hL).π (k.addNat 2)) hsymm

/-- Changing enumerations from `φ` to `ψ` gives an explicit `LatinSquare.Isotopism` on `toMOLS`. -/
noncomputable def isotopismToMOLS {α β : Type*} (φ : ∀ i : Fin (q + 2), α ≃ A.X i)
    (ψ : ∀ i : Fin (q + 2), β ≃ A.X i) (k : Fin q) :
    LatinSquare.Isotopism (A.toMOLS φ k) (A.toMOLS ψ k) :=
  ⟨(φ 0).trans (ψ 0).symm, (φ 1).trans (ψ 1).symm, (φ (k.addNat 2)).trans (ψ (k.addNat 2)).symm,
    fun _ _ ↦ by simp⟩

/-- Changing level enumerations `φ` to `ψ` preserves the isotopy class of `A.toMOLS φ k`. -/
theorem isotopic_toMOLS {α β : Type*} (φ : ∀ i : Fin (q + 2), α ≃ A.X i)
    (ψ : ∀ i : Fin (q + 2), β ≃ A.X i) (k : Fin q) :
    (A.toMOLS φ k).Isotopic (A.toMOLS ψ k) := ⟨A.isotopismToMOLS φ ψ k⟩

end ToMOLS
end OrthogonalArray2

namespace HetMOLS
/-- Canonical bijection between isotopisms `M₁.Isotopism M₂` and `M₁.toOA.Isotopism M₂.toOA`. -/
noncomputable def isotopismEquiv {q n : ℕ} (M₁ : HetMOLS.{u} q n) (M₂ : HetMOLS.{v} q n) :
    M₁.Isotopism M₂ ≃ M₁.toOA.Isotopism M₂.toOA where
  toFun φ :=
    { σ := φ.rowEquiv.prodCongr φ.colEquiv
      σX
        | ⟨0, _⟩ => φ.rowEquiv | ⟨1, _⟩ => φ.colEquiv
        | ⟨k + 2, hk⟩ => φ.symEquiv ⟨k, Nat.lt_of_add_lt_add_right hk⟩
      comm
        | ⟨0, _⟩, ⟨_, _⟩ => rfl | ⟨1, _⟩, ⟨_, _⟩ => rfl
        | ⟨k + 2, hk⟩, ⟨r, c⟩ => (φ.map_apply ⟨k, Nat.lt_of_add_lt_add_right hk⟩ r c).symm }
  invFun ψ :=
    { rowEquiv := ψ.σX 0
      colEquiv := ψ.σX ⟨1, by omega⟩
      symEquiv := fun k ↦ ψ.σX (k.addNat 2)
      map_apply := fun k r c ↦ by
        have hk : M₂.L k (ψ.σ (r, c)).1 (ψ.σ (r, c)).2 = (ψ.σX (k.addNat 2)) (M₁.L k r c) :=
          ψ.comm (k.addNat 2) (r, c)
        exact hk.symm.trans (congrArg₂ (M₂.L k) (ψ.comm 0 (r, c)) (ψ.comm ⟨1, by omega⟩ (r, c))) }
  left_inv _ := by ext <;> rfl
  right_inv _ :=
    OrthogonalArray2.Isotopism.ext_pair (i := 0) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by simp)) rfl rfl

/-- Two heterogeneous MOLS families are isotopic iff their associated orthogonal arrays are. -/
theorem isotopic_iff_toOA_isotopic {q n : ℕ} {M₁ : HetMOLS.{u} q n} {M₂ : HetMOLS.{v} q n} :
    M₁.Isotopic M₂ ↔ M₁.toOA.Isotopic M₂.toOA := Equiv.nonempty_congr (isotopismEquiv M₁ M₂)
end HetMOLS

/-- Two orthogonal arrays `A₁, A₂` are isotopic iff `A₁.toHetMOLS` and `A₂.toHetMOLS` are. -/
theorem OrthogonalArray2.isotopic_toHetMOLS_iff {q n : ℕ} {A₁ : OrthogonalArray2.{u} q n}
    {A₂ : OrthogonalArray2.{v} q n} :
    A₁.toHetMOLS.Isotopic A₂.toHetMOLS ↔ A₁.Isotopic A₂ := by
  rw [HetMOLS.isotopic_iff_toOA_isotopic]
  exact ⟨fun h ↦ A₁.isotopic_toHetMOLS_toOA.symm.trans (h.trans A₂.isotopic_toHetMOLS_toOA),
    fun h ↦ A₁.isotopic_toHetMOLS_toOA.trans (h.trans A₂.isotopic_toHetMOLS_toOA.symm)⟩

/-- Exact equivalence between isotopy classes of `HetMOLS q n` and `OrthogonalArray2 q n`. -/
noncomputable def hetMOLSQuotientEquiv (q n : ℕ) :
    Quotient (HetMOLS.isotopicSetoid.{u} q n) ≃
      Quotient (OrthogonalArray2.isotopicSetoid.{u} q n) where
  toFun := Quotient.map' HetMOLS.toOA fun _ _ h ↦ HetMOLS.isotopic_iff_toOA_isotopic.mp h
  invFun := Quotient.map' OrthogonalArray2.toHetMOLS
    fun _ _ h ↦ OrthogonalArray2.isotopic_toHetMOLS_iff.mpr h
  left_inv := Quotient.ind fun M ↦ by
    change Quotient.mk'' M.toOA.toHetMOLS = Quotient.mk'' M; rw [OrthogonalArray2.toHetMOLS_toOA]
  right_inv := Quotient.ind fun A ↦ Quotient.sound A.isotopic_toHetMOLS_toOA

end MOLSBridges

/-! ### Maximum MOLS count `maxMOLS`, `macneishBound`, Bose–Shrikhande & MacNeish–Mann bounds -/

section MaxMOLSAndMacNeish

/-- The set of cardinalities `q : ℕ` admitting `q` mutually orthogonal Latin squares on `Fin n`. -/
def molsSet (n : ℕ) : Set ℕ := {q : ℕ | ∃ F : Fin q → LatinSquare (Fin n), AreMutuallyOrthogonal F}

lemma molsSet_def (n : ℕ) :
    molsSet n = {q : ℕ | ∃ F : Fin q → LatinSquare (Fin n), AreMutuallyOrthogonal F} := rfl

@[simp, grind =] lemma mem_molsSet_iff {n q : ℕ} :
    q ∈ molsSet n ↔ ∃ F : Fin q → LatinSquare (Fin n), AreMutuallyOrthogonal F := Iff.rfl

private lemma nonempty_molsSet (n : ℕ) : (molsSet n).Nonempty := ⟨0, Fin.elim0, fun i ↦ i.elim0⟩

/-- Maximum number `N(n)` of mutually orthogonal Latin squares of order `n` (`2 ≤ n`). -/
noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ F : Fin q → LatinSquare (Fin n), AreMutuallyOrthogonal F}

lemma maxMOLS_def (n : ℕ) :
    maxMOLS n = sSup {q : ℕ | ∃ F : Fin q → LatinSquare (Fin n), AreMutuallyOrthogonal F} := rfl

private lemma le_sub_one_of_mem_molsSet {n q : ℕ} (hn : 2 ≤ n) (hq : q ∈ molsSet n) :
    q ≤ n - 1 := by
  obtain ⟨F, hF⟩ := hq
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hle := card_add_one_le_of_areMutuallyOrthogonal hF
  rw [Fintype.card_fin, Fintype.card_fin] at hle; omega

/-- For `2 ≤ n`, `molsSet n` is bounded above (by `n - 1`). -/
theorem bddAbove_molsSet {n : ℕ} (hn : 2 ≤ n) : BddAbove (molsSet n) :=
  ⟨n - 1, fun _ hq ↦ le_sub_one_of_mem_molsSet hn hq⟩

/-- For `2 ≤ n`, `maxMOLS n ≤ n - 1`. -/
theorem maxMOLS_le_sub_one {n : ℕ} (hn : 2 ≤ n) : maxMOLS n ≤ n - 1 := by
  rw [maxMOLS_def, ← molsSet_def]
  exact csSup_le (nonempty_molsSet n) fun _ hq ↦ le_sub_one_of_mem_molsSet hn hq

/-- Any mutually orthogonal `q`-tuple on `Fin n` (`2 ≤ n`) satisfies `q ≤ maxMOLS n`. -/
theorem le_maxMOLS_of_areMutuallyOrthogonal {n q : ℕ} (hn : 2 ≤ n)
    {F : Fin q → LatinSquare (Fin n)} (hF : AreMutuallyOrthogonal F) : q ≤ maxMOLS n := by
  rw [maxMOLS_def, ← molsSet_def]; exact le_csSup (bddAbove_molsSet hn) ⟨F, hF⟩

/-- For `2 ≤ n`, `maxMOLS n` is attained by a mutually orthogonal family on `Fin n`. -/
theorem exists_areMutuallyOrthogonal_maxMOLS {n : ℕ} (hn : 2 ≤ n) :
    ∃ F : Fin (maxMOLS n) → LatinSquare (Fin n), AreMutuallyOrthogonal F := by
  rw [← mem_molsSet_iff, maxMOLS_def, ← molsSet_def]
  exact Nat.sSup_mem (nonempty_molsSet n) (bddAbove_molsSet hn)

/-- For `2 ≤ n`, `q` mutually orthogonal Latin squares of order `n` exist iff `q ≤ maxMOLS n`. -/
theorem mem_molsSet_iff_le_maxMOLS {n q : ℕ} (hn : 2 ≤ n) :
    q ∈ molsSet n ↔ q ≤ maxMOLS n := by
  refine ⟨fun ⟨F, hF⟩ ↦ le_maxMOLS_of_areMutuallyOrthogonal hn hF, fun hle ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_areMutuallyOrthogonal_maxMOLS hn
  exact ⟨fun k ↦ F (Fin.castLE hle k), fun _ _ hij ↦ hF ((Fin.castLE_injective hle).ne hij)⟩

/-- Every prime-power order `p ^ k` (`p` prime, `k ≠ 0`) attains `maxMOLS (p ^ k) = p ^ k - 1`. -/
theorem maxMOLS_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    maxMOLS (p ^ k) = p ^ k - 1 := by
  have hpk : 2 ≤ p ^ k := (by simpa using hp.two_le : 2 ≤ p ^ 1).trans
    (Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hk))
  obtain ⟨F, hF⟩ := existsCompleteMOLS_of_prime_pow hp hk
  exact le_antisymm (maxMOLS_le_sub_one hpk) (le_maxMOLS_of_areMutuallyOrthogonal hpk hF)

/-- At order `2`, `maxMOLS 2 = 1` (single Latin squares exist, orthogonal pairs do not). -/
@[simp] theorem maxMOLS_two : maxMOLS 2 = 1 := by
  simpa using maxMOLS_prime_pow Nat.prime_two one_ne_zero

/-- Bose–Shrikhande binary product inequality: for `2 ≤ m, n`,
`min (maxMOLS m) (maxMOLS n) ≤ maxMOLS (m * n)`. -/
theorem min_maxMOLS_le_maxMOLS_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    min (maxMOLS m) (maxMOLS n) ≤ maxMOLS (m * n) := by
  obtain ⟨Fm, hFm⟩ := (mem_molsSet_iff_le_maxMOLS hm).mpr (Nat.min_le_left _ _)
  obtain ⟨Fn, hFn⟩ := (mem_molsSet_iff_le_maxMOLS hn).mpr (Nat.min_le_right _ _)
  let P := (OrthogonalArray2.ofMOLS (Nat.card_fin m) Fm hFm).prod
    (OrthogonalArray2.ofMOLS (Nat.card_fin n) Fn hFn)
  have hmn : 2 ≤ m * n := (by decide : 2 ≤ 2 * 2).trans (Nat.mul_le_mul hm hn)
  exact le_maxMOLS_of_areMutuallyOrthogonal hmn
    (P.areMutuallyOrthogonal_toMOLS fun _ ↦ finProdFinEquiv.symm)

/-- Bose–Shrikhande finite-product inequality: for nonempty `s` with `2 ≤ m i` on `s`,
`s.inf' hs (fun i ↦ maxMOLS (m i)) ≤ maxMOLS (∏ i ∈ s, m i)`. -/
theorem le_maxMOLS_prod {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {m : ι → ℕ}
    (hm : ∀ i ∈ s, 2 ≤ m i) :
    s.inf' hs (fun i ↦ maxMOLS (m i)) ≤ maxMOLS (∏ i ∈ s, m i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    have hma : 2 ≤ m a := hm a (Finset.mem_cons_self a t)
    have hmt : ∀ i ∈ t, 2 ≤ m i := fun i hi ↦ hm i (Finset.mem_cons_of_mem hi)
    have hprod_two : 2 ≤ ∏ i ∈ t, m i := by
      obtain ⟨b, hb⟩ := ht
      exact (hmt b hb).trans (Finset.single_le_prod (fun i hi ↦ by have := hmt i hi; omega) hb)
    rw [Finset.inf'_cons, Finset.prod_cons]
    exact (min_le_min_left (maxMOLS (m a)) (ih hmt)).trans
      (min_maxMOLS_le_maxMOLS_mul hma hprod_two)

/-- MacNeish's arithmetic lower-bound function
`f(n) = min_{p ∈ n.primeFactors} (p ^ (n.factorization p)) - 1` for `2 ≤ n` (`0` for `n ≤ 1`). -/
noncomputable def macneishBound (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then
    (n.primeFactors.image (fun p ↦ p ^ (n.factorization p))).min' (h.image _) - 1
  else 0

lemma macneishBound_def (n : ℕ) :
    macneishBound n = if h : n.primeFactors.Nonempty then
      (n.primeFactors.image (fun p ↦ p ^ (n.factorization p))).min' (h.image _) - 1 else 0 := rfl

/-- Every integer `n ≥ 2` has a nonempty `Finset` of prime factors `n.primeFactors`. -/
theorem primeFactors_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : n.primeFactors.Nonempty :=
  ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩

/-- For every prime factor `p ∈ n.primeFactors`, `macneishBound n ≤ p ^ (n.factorization p) - 1`. -/
theorem macneishBound_le_pow_sub_one {n p : ℕ} (hp : p ∈ n.primeFactors) :
    macneishBound n ≤ p ^ (n.factorization p) - 1 := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  simp only [macneishBound_def, hne, ↓reduceDIte]
  exact Nat.sub_le_sub_right (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)) 1

/-- For `2 ≤ n`, `macneishBound n` is attained at some prime factor `p ∈ n.primeFactors`. -/
theorem exists_primeFactor_macneishBound_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ p ∈ n.primeFactors, macneishBound n = p ^ (n.factorization p) - 1 := by
  have hne := primeFactors_nonempty_of_two_le hn
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (n.primeFactors.image (fun p ↦ p ^ (n.factorization p))) (hne.image _))
  exact ⟨p, hp, by simp only [macneishBound_def, hne, ↓reduceDIte, hpeq]⟩

/-- MacNeish–Mann lower bound: for every `2 ≤ n`, `macneishBound n ≤ maxMOLS n`. -/
theorem macneishBound_le_maxMOLS {n : ℕ} (hn : 2 ≤ n) :
    macneishBound n ≤ maxMOLS n := by
  have hne := primeFactors_nonempty_of_two_le hn
  have hne0 : n ≠ 0 := by omega
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization hne0).symm
  have hp_two : ∀ p ∈ n.primeFactors, 2 ≤ p ^ (n.factorization p) := fun p hp ↦ by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos := Nat.Prime.factorization_pos_of_dvd hprime hne0 (Nat.dvd_of_mem_primeFactors hp)
    exact (by simpa using hprime.two_le : 2 ≤ p ^ 1).trans (Nat.pow_le_pow_right hprime.pos hpos)
  calc
    macneishBound n ≤ n.primeFactors.inf' hne (fun p ↦ maxMOLS (p ^ (n.factorization p))) := by
      refine Finset.le_inf' hne _ fun p hp ↦ ?_
      have hne_zero : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
      rw [maxMOLS_prime_pow (Nat.prime_of_mem_primeFactors hp) hne_zero]
      exact macneishBound_le_pow_sub_one hp
    _ ≤ maxMOLS (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) := le_maxMOLS_prod hne hp_two
    _ = maxMOLS n := by rw [hprod_eq]

/-- Explicit evaluation `macneishBound 105 = 2` (`105 = 3 * 5 * 7`, so `min {3, 5, 7} - 1 = 2`). -/
theorem macneishBound_105 : macneishBound 105 = 2 := by
  have hprime3 : Nat.Prime 3 := by decide
  have h3_mem : 3 ∈ (105 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime3, by decide, by decide⟩
  have h3_fac : (105 : ℕ).factorization 3 = 1 := by
    rw [(by decide : (105 : ℕ) = 3 * 35), Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self hprime3,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hle : macneishBound 105 ≤ 2 := by
    have h := macneishBound_le_pow_sub_one h3_mem; rw [h3_fac] at h; simpa using h
  obtain ⟨p, hp, hpeq⟩ := exists_primeFactor_macneishBound_eq (by decide : 2 ≤ 105)
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 105 := Nat.dvd_of_mem_primeFactors hp
  have hp_ne_two : p ≠ 2 := by rintro rfl; revert hdvd; decide
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have hv := Nat.Prime.factorization_pos_of_dvd hprime (by decide) hdvd
  have hpow : 3 ≤ p ^ ((105 : ℕ).factorization p) :=
    (by simpa using hp3 : 3 ≤ p ^ 1).trans (Nat.pow_le_pow_right hprime.pos hv)
  omega

end MaxMOLSAndMacNeish

/-- Positive and negative witnesses for `IsOrthogonalArray 3 2 1` over `ZMod 3 × ZMod 3`. -/
theorem exists_isOrthogonalArray_and_not_zmodThree :
    (∃ A : Fin 3 → ZMod 3 × ZMod 3 → ZMod 3, IsOrthogonalArray 3 2 1 A) ∧
      ∃ A : Fin 3 → ZMod 3 × ZMod 3 → ZMod 3, ¬ IsOrthogonalArray 3 2 1 A := by
  let B := OrthogonalArray2.ofMOLS (Nat.card_zmod 3)
    (fun _ : Fin 1 ↦ LatinSquare.add (ZMod 3)) (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim)
  refine ⟨⟨B.π, B.isOrthogonalArray_of_equiv fun _ ↦ Equiv.refl (ZMod 3)⟩,
    ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  have hcard := (h ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩ (fun _ ↦ 1)).2
  have hpos : 0 < Nat.card {col : ZMod 3 × ZMod 3 // ∀ _ : Fin 2, (0 : ZMod 3) = 1} := by
    rw [hcard]; exact Nat.zero_lt_one
  obtain ⟨⟨_, hc⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact absurd (hc 0) (by decide)

end LatinSquare
