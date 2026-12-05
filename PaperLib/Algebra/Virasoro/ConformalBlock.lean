module

public import PaperLib.Algebra.Virasoro.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Multiset.Sort

/-!
# Virasoro Verma Modules, Shapovalov Forms, and 4-Point Conformal Blocks

Constructs descending positive integer partitions `DescPart` and their levelwise equivalence with
`Nat.Partition N`, the Virasoro Verma module `Verma K c Δ` over any commutative `ℚ`-algebra `K`,
the Kac--Shapovalov contravariant bilinear form and Gram matrix (at levels `0`, `1`, `2`), and
the 4-point Virasoro conformal block formal power series `conformalBlockSeries`.
-/

public section
namespace LieAlgebra
namespace Virasoro

/-! ### 1. Descending Partitions and Equivalence with `Nat.Partition` -/

section DescPart
/-- Finite nonincreasing lists of strictly positive integers, indexing a PBW Verma basis. -/
@[ext] structure DescPart where
  /-- Underlying list of positive parts in nonincreasing order. -/
  parts : List ℕ
  /-- The parts are pairwise nonincreasing (`a ≥ b`). -/
  sorted : parts.Pairwise (· ≥ ·)
  /-- Every part is strictly positive. -/
  pos : ∀ k ∈ parts, 0 < k

/-- Decidable equality on `DescPart`, inherited from `List ℕ`. -/
instance instDecidableEqDescPart : DecidableEq DescPart := fun a b ↦
  decidable_of_iff (a.parts = b.parts) ⟨DescPart.ext, congrArg DescPart.parts⟩

namespace DescPart
/-- The empty descending partition `[]`. -/
def empty : DescPart := ⟨[], List.Pairwise.nil, fun _ h ↦ by simp at h⟩

@[simp, grind =] theorem empty_parts : empty.parts = [] := by rfl

/-- Inhabited instance on `DescPart`, given by `empty`. -/
instance instInhabited : Inhabited DescPart := ⟨empty⟩

/-- The weight (sum of parts) of a descending partition. -/
def weight (l : DescPart) : ℕ := l.parts.sum

theorem weight_def (l : DescPart) : l.weight = l.parts.sum := by rfl

@[simp, grind =] theorem weight_empty : empty.weight = 0 := by rfl

/-- The length (number of parts) of a descending partition. -/
def length (l : DescPart) : ℕ := l.parts.length

theorem length_def (l : DescPart) : l.length = l.parts.length := by rfl

@[simp, grind =] theorem length_empty : empty.length = 0 := by rfl

/-- Prepending a positive part `k` greater than or equal to every existing part of `l`. -/
def cons (k : ℕ) (hk : 0 < k) (l : DescPart) (hhead : ∀ a ∈ l.parts, a ≤ k) : DescPart :=
  ⟨k :: l.parts, List.pairwise_cons.mpr ⟨hhead, l.sorted⟩,
    fun j hj ↦ (List.mem_cons.mp hj).elim (· ▸ hk) (l.pos j)⟩

@[simp, grind =] theorem cons_parts (k : ℕ) (hk : 0 < k) (l : DescPart)
    (h : ∀ a ∈ l.parts, a ≤ k) : (cons k hk l h).parts = k :: l.parts := by rfl

@[simp, grind =] theorem weight_cons (k : ℕ) (hk : 0 < k) (l : DescPart)
    (h : ∀ a ∈ l.parts, a ≤ k) : (cons k hk l h).weight = k + l.weight := by simp [weight_def]

@[simp, grind =] theorem length_cons (k : ℕ) (hk : 0 < k) (l : DescPart)
    (h : ∀ a ∈ l.parts, a ≤ k) : (cons k hk l h).length = l.length + 1 := by simp [length_def]

/-- Singleton descending partition `[k]` for `0 < k`. -/
def singleton (k : ℕ) (hk : 0 < k) : DescPart := cons k hk empty (fun _ h ↦ by simp at h)

theorem singleton_def (k : ℕ) (hk : 0 < k) :
    singleton k hk = cons k hk empty (fun _ h ↦ by simp at h) := by rfl

@[simp, grind =] theorem singleton_parts (k : ℕ) (hk : 0 < k) :
    (singleton k hk).parts = [k] := by rfl

@[simp, grind =] theorem weight_singleton (k : ℕ) (hk : 0 < k) :
    (singleton k hk).weight = k := by simp [weight_def]

/-- Tail of a descending partition. -/
def tail (l : DescPart) : DescPart :=
  ⟨l.parts.tail, l.sorted.tail, fun j hj ↦ l.pos j (List.mem_of_mem_tail hj)⟩

@[simp, grind =] theorem tail_parts (l : DescPart) : l.tail.parts = l.parts.tail := by rfl

@[simp, grind =] theorem tail_cons (k : ℕ) (hk : 0 < k) (l : DescPart)
    (h : ∀ a ∈ l.parts, a ≤ k) : (cons k hk l h).tail = l := by rfl

@[simp, grind =] theorem weight_eq_zero_iff {l : DescPart} : l.weight = 0 ↔ l = empty := by
  refine ⟨fun h ↦ DescPart.ext ?_, fun h ↦ by subst h; rfl⟩
  cases hps : l.parts with | nil => exact empty_parts.symm | cons k _ =>
    have := l.pos k (hps ▸ List.mem_cons_self); simp [weight_def, hps] at h; omega

/-- Decomposition of a descending partition into `empty` or `cons`. -/
theorem eq_empty_or_cons (l : DescPart) : l = empty ∨ ∃ (k : ℕ) (hk : 0 < k) (ls : DescPart)
    (hls : ∀ a ∈ ls.parts, a ≤ k), l = cons k hk ls hls := by
  cases hps : l.parts with | nil => exact Or.inl (DescPart.ext hps) | cons k ks =>
    have hp := List.pairwise_cons.mp (hps ▸ l.sorted)
    exact Or.inr ⟨k, l.pos k (hps ▸ List.mem_cons_self), ⟨ks, hp.2, fun j hj ↦
      l.pos j (hps ▸ List.mem_cons_of_mem k hj)⟩, hp.1, DescPart.ext (by simp [hps])⟩
end DescPart

private lemma ge_tr : IsTrans ℕ (· ≥ ·) := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩

private lemma ge_as : Std.Antisymm (fun a b : ℕ ↦ a ≥ b) := ⟨fun _ _ h₁ h₂ ↦ le_antisymm h₂ h₁⟩

private lemma ge_to : Std.Total (fun a b : ℕ ↦ a ≥ b) := ⟨fun a b ↦ le_total b a⟩

private noncomputable def geSort (s : Multiset ℕ) : List ℕ :=
  @Multiset.sort ℕ s (· ≥ ·) _ ge_tr ge_as ge_to

private lemma geSort_pw (s : Multiset ℕ) : (geSort s).Pairwise (· ≥ ·) :=
  @Multiset.pairwise_sort ℕ s (· ≥ ·) _ ge_tr ge_as ge_to

private lemma geSort_eq (s : Multiset ℕ) : (geSort s : Multiset ℕ) = s :=
  @Multiset.sort_eq ℕ s (· ≥ ·) _ ge_tr ge_as ge_to

private lemma pext {N : ℕ} {p q : Nat.Partition N} (h : p.parts = q.parts) : p = q := by
  cases p; cases q; congr

/-- Level-`N` equivalence between descending partitions of weight `N` and `Nat.Partition N`. -/
noncomputable def descPartLevelEquiv (N : ℕ) :
    { l : DescPart // l.weight = N } ≃ Nat.Partition N where
  toFun x := ⟨(x.1.parts : Multiset ℕ), fun h ↦ x.1.pos _ (Multiset.mem_coe.mp h),
    by simpa [DescPart.weight_def] using x.2⟩
  invFun p := ⟨⟨geSort p.parts, geSort_pw p.parts, fun _ hk ↦
    p.parts_pos (geSort_eq p.parts ▸ Multiset.mem_coe.mpr hk)⟩,
    by rw [DescPart.weight_def, ← Multiset.sum_coe, geSort_eq p.parts, p.parts_sum]⟩
  left_inv x := by
    apply Subtype.ext
    apply DescPart.ext
    dsimp
    exact List.Perm.eq_of_pairwise' (geSort_pw _) x.1.sorted
      (Multiset.coe_eq_coe.mp (geSort_eq (x.1.parts : Multiset ℕ)))
  right_inv p := pext (geSort_eq p.parts)

@[simp, grind =] theorem descPartLevelEquiv_apply_parts (N : ℕ)
    (x : { l : DescPart // l.weight = N }) :
    (descPartLevelEquiv N x).parts = (x.1.parts : Multiset ℕ) := by
  dsimp [descPartLevelEquiv]

/-- The underlying multiset of `(descPartLevelEquiv N).symm p` equals `p.parts`. -/
theorem descPartLevelEquiv_symm_coe_parts (N : ℕ) (p : Nat.Partition N) :
    (((descPartLevelEquiv N).symm p).1.parts : Multiset ℕ) = p.parts := by
  rw [← descPartLevelEquiv_apply_parts]
  exact congrArg Nat.Partition.parts ((descPartLevelEquiv N).apply_symm_apply p)

/-- Equivalence between descending partitions `DescPart` and `(N : ℕ) × Nat.Partition N`. -/
noncomputable def descPartEquivSigma : DescPart ≃ (N : ℕ) × Nat.Partition N where
  toFun l := ⟨l.weight, descPartLevelEquiv l.weight ⟨l, rfl⟩⟩
  invFun p := ((descPartLevelEquiv p.1).symm p.2).1
  left_inv l := by change ((descPartLevelEquiv l.weight).symm _).1 = l; simp
  right_inv p := by
    rcases p with ⟨N, q⟩
    dsimp
    have hw : ((descPartLevelEquiv N).symm q).1.weight = N := ((descPartLevelEquiv N).symm q).2
    have hparts : (((descPartLevelEquiv N).symm q).1.parts : Multiset ℕ) = q.parts :=
      descPartLevelEquiv_symm_coe_parts N q
    refine Sigma.ext hw ?_
    generalize ((descPartLevelEquiv N).symm q).1 = l at hw hparts ⊢
    cases hw
    exact heq_of_eq (pext (by simpa using hparts))

@[simp, grind =] theorem descPartEquivSigma_apply_fst (l : DescPart) :
    (descPartEquivSigma l).1 = l.weight := by dsimp [descPartEquivSigma]

/-- Finiteness of `{ l : DescPart // l.weight = N }`. -/
noncomputable instance instFintypeDescPartLevel (N : ℕ) :
    Fintype { l : DescPart // l.weight = N } :=
  Fintype.ofEquiv (Nat.Partition N) (descPartLevelEquiv N).symm

/-- The indiscrete partition `2 = 2` in `Nat.Partition 2`. -/
def partitionTwoIndiscrete : Nat.Partition 2 := Nat.Partition.indiscrete 2

/-- The partition `2 = 1 + 1` in `Nat.Partition 2`. -/
def partitionTwoOnes : Nat.Partition 2 := ⟨{1, 1}, by simp, rfl⟩

@[simp, grind =] theorem partitionTwoIndiscrete_parts :
    partitionTwoIndiscrete.parts = {2} := Nat.Partition.indiscrete_parts (by decide)

@[simp, grind =] theorem partitionTwoOnes_parts : partitionTwoOnes.parts = {1, 1} := by rfl

private lemma p2_ne : partitionTwoIndiscrete ≠ partitionTwoOnes := fun h ↦ by
  simpa [partitionTwoIndiscrete_parts, partitionTwoOnes_parts] using
    congrArg (Multiset.card ∘ Nat.Partition.parts) h

private lemma dp_w2 (l : DescPart) (hw : l.weight = 2) : l = DescPart.singleton 2 (by decide) ∨
    l = DescPart.cons 1 Nat.one_pos (DescPart.singleton 1 Nat.one_pos) (by simp) := by
  rcases hps : l.parts with _ | ⟨k, _ | ⟨k', _ | ⟨m, _⟩⟩⟩
  · simp [DescPart.weight_def, hps] at hw
  · simp only [DescPart.weight_def, hps, List.sum_cons, List.sum_nil, add_zero] at hw
    exact Or.inl (DescPart.ext (by simp [hps, hw]))
  · have := l.pos k (hps ▸ by simp); have := l.pos k' (hps ▸ by simp)
    simp [DescPart.weight_def, hps] at hw; exact Or.inr (DescPart.ext (by simp [hps]; omega))
  · have := l.pos k (hps ▸ by simp); have := l.pos k' (hps ▸ by simp)
    have := l.pos m (hps ▸ by simp); simp [DescPart.weight_def, hps] at hw; omega

private noncomputable def p2_equiv : Nat.Partition 2 ≃ Fin 2 where
  toFun p := if p = partitionTwoIndiscrete then 0 else 1
  invFun i := if i = 0 then partitionTwoIndiscrete else partitionTwoOnes
  left_inv p := by
    dsimp; by_cases hp : p = partitionTwoIndiscrete; · simp [hp]
    simp only [hp, ↓reduceIte, one_ne_zero]; have h1 := descPartLevelEquiv_symm_coe_parts 2 p
    rcases dp_w2 _ ((descPartLevelEquiv 2).symm p).2 with h | h <;> rw [h] at h1
    · exact absurd (pext (h1.symm.trans partitionTwoIndiscrete_parts.symm)) hp
    · exact (pext (h1.symm.trans partitionTwoOnes_parts.symm)).symm
  right_inv i := by fin_cases i <;> simp [p2_ne.symm]

private lemma dp_single {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) (hp : p.parts = {n}) :
    ((descPartLevelEquiv n).symm p).1 = DescPart.singleton n hn := by
  have h1 := descPartLevelEquiv_symm_coe_parts n p; rw [hp] at h1
  rcases List.length_eq_one_iff.mp (by simpa using congrArg Multiset.card h1) with ⟨a, ha⟩
  exact DescPart.ext (by rw [ha, show a = n by simpa [ha] using congrArg Multiset.sum h1]; rfl)

private lemma dp_zero : ((descPartLevelEquiv 0).symm default).1 = DescPart.empty :=
  DescPart.weight_eq_zero_iff.mp ((descPartLevelEquiv 0).symm default).2

private lemma dp_two_ones : ((descPartLevelEquiv 2).symm partitionTwoOnes).1 =
    DescPart.cons 1 Nat.one_pos (DescPart.singleton 1 Nat.one_pos) (by simp) :=
  (dp_w2 _ ((descPartLevelEquiv 2).symm partitionTwoOnes).2).resolve_left fun h ↦ p2_ne.symm
    (pext (by simpa [h] using descPartLevelEquiv_symm_coe_parts 2 partitionTwoOnes))
end DescPart

/-! ### 2. Virasoro Verma Modules and Lie Module Structure -/

/-- The Virasoro Verma module `V(c, Δ)` of central charge `c` and highest weight `Δ`, realized
on the PBW basis indexed by descending partitions `DescPart`. -/
@[ext] structure Verma (K : Type*) [CommRing K] (c Δ : K) where
  /-- Underlying finitely supported `DescPart`-indexed coordinate function. -/
  toFinsupp : DescPart →₀ K

namespace Verma
section LinearStructure
variable {K : Type*} [CommRing K] {c Δ : K}
/-- Componentwise additive commutative group structure on `Verma K c Δ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Verma K c Δ) where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩; add_assoc _ _ _ := Verma.ext (add_assoc _ _ _)
  zero_add _ := Verma.ext (zero_add _); add_zero _ := Verma.ext (add_zero _)
  nsmul_zero _ := Verma.ext (zero_nsmul _); nsmul_succ _ _ := Verma.ext (succ_nsmul _ _)
  zsmul_zero' _ := Verma.ext (zero_zsmul _); neg_add_cancel _ := Verma.ext (neg_add_cancel _)
  zsmul_neg' _ _ := Verma.ext (SubNegMonoid.zsmul_neg' _ _)
  zsmul_succ' _ _ := Verma.ext (SubNegMonoid.zsmul_succ' _ _)
  add_comm _ _ := Verma.ext (add_comm _ _); sub_eq_add_neg _ _ := Verma.ext (sub_eq_add_neg _ _)

/-- Inhabited instance on `Verma K c Δ`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (Verma K c Δ) := ⟨0⟩

/-- Componentwise `K`-module structure on `Verma K c Δ`. -/
noncomputable instance instModule : Module K (Verma K c Δ) where
  smul r x := ⟨r • x.toFinsupp⟩; one_smul _ := Verma.ext (one_smul _ _)
  mul_smul _ _ _ := Verma.ext (mul_smul _ _ _); smul_zero _ := Verma.ext (smul_zero _)
  smul_add _ _ _ := Verma.ext (smul_add _ _ _); add_smul _ _ _ := Verma.ext (add_smul _ _ _)
  zero_smul x := Verma.ext (zero_smul K x.toFinsupp)

@[simp, grind =] theorem zero_toFinsupp : (0 : Verma K c Δ).toFinsupp = 0 := by rfl

@[simp, grind =] theorem add_toFinsupp (x y : Verma K c Δ) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl

@[simp, grind =] theorem neg_toFinsupp (x : Verma K c Δ) : (-x).toFinsupp = -x.toFinsupp := by rfl

@[simp, grind =] theorem sub_toFinsupp (x y : Verma K c Δ) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl

@[simp, grind =] theorem smul_toFinsupp (r : K) (x : Verma K c Δ) :
    (r • x).toFinsupp = r • x.toFinsupp := by rfl

@[simp, grind =] theorem nsmul_toFinsupp (n : ℕ) (x : Verma K c Δ) :
    (n • x).toFinsupp = n • x.toFinsupp := by rfl

@[simp, grind =] theorem zsmul_toFinsupp (z : ℤ) (x : Verma K c Δ) :
    (z • x).toFinsupp = z • x.toFinsupp := by rfl

variable (K c Δ)
/-- Canonical `K`-linear equivalence `(DescPart →₀ K) ≃ₗ[K] Verma K c Δ` identifying a Virasoro
Verma module with finitely supported `K`-linear combinations of descending partitions. -/
def ofDescPartFinsupp : (DescPart →₀ K) ≃ₗ[K] Verma K c Δ where
  toFun f := ⟨f⟩; invFun x := x.toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional formula for `Verma.ofDescPartFinsupp`. -/
theorem ofDescPartFinsupp_def (f : DescPart →₀ K) : ofDescPartFinsupp K c Δ f = ⟨f⟩ := by rfl

@[simp, grind =] theorem toFinsupp_ofDescPartFinsupp (f : DescPart →₀ K) :
    (ofDescPartFinsupp K c Δ f).toFinsupp = f := by rfl

@[simp, grind =] theorem ofDescPartFinsupp_toFinsupp (x : Verma K c Δ) :
    ofDescPartFinsupp K c Δ x.toFinsupp = x := by rfl

@[simp, grind =] theorem ofDescPartFinsupp_symm_apply (x : Verma K c Δ) :
    (ofDescPartFinsupp K c Δ).symm x = x.toFinsupp := by rfl

/-- Alias for `LieAlgebra.Virasoro.Verma.ofDescPartFinsupp`. -/
abbrev ofFinsupp : (DescPart →₀ K) ≃ₗ[K] Verma K c Δ := ofDescPartFinsupp K c Δ

/-- `Verma.ofFinsupp` coincides with `Verma.ofDescPartFinsupp`. -/
theorem ofFinsupp_eq_ofDescPartFinsupp :
    ofFinsupp K c Δ = ofDescPartFinsupp K c Δ := by rfl

/-- Definitional formula for `Verma.ofFinsupp`. -/
theorem ofFinsupp_def (f : DescPart →₀ K) : ofFinsupp K c Δ f = ⟨f⟩ := by rfl

/-- Coordinate extraction for `Verma.ofFinsupp`. -/
theorem toFinsupp_ofFinsupp (f : DescPart →₀ K) :
    (ofFinsupp K c Δ f).toFinsupp = f := by rfl

/-- Inverse evaluation for `Verma.ofFinsupp`. -/
theorem ofFinsupp_symm_apply (x : Verma K c Δ) :
    (ofFinsupp K c Δ).symm x = x.toFinsupp := by rfl

/-- The PBW basis vector `|l⟩` indexed by `l : DescPart`. -/
noncomputable def ket (l : DescPart) : Verma K c Δ :=
  ofDescPartFinsupp K c Δ (Finsupp.single l 1)

theorem ket_def (l : DescPart) :
    ket K c Δ l = ofDescPartFinsupp K c Δ (Finsupp.single l 1) := by rfl

@[simp, grind =] theorem ket_toFinsupp (l : DescPart) :
    (ket K c Δ l).toFinsupp = Finsupp.single l 1 := by rfl

/-- The highest-weight vacuum vector `|0⟩ = |[]⟩` of `Verma K c Δ`. -/
noncomputable def vacuum : Verma K c Δ := ket K c Δ DescPart.empty

theorem vacuum_def : vacuum K c Δ = ket K c Δ DescPart.empty := by rfl

@[simp, grind =] theorem vacuum_toFinsupp :
    (vacuum K c Δ).toFinsupp = Finsupp.single DescPart.empty 1 := by rfl

/-- Canonical `DescPart`-indexed `K`-basis of `Verma K c Δ`, sending `l ↦ |l⟩`. -/
noncomputable def basis : Module.Basis DescPart K (Verma K c Δ) :=
  Finsupp.basisSingleOne.map (ofDescPartFinsupp K c Δ)

@[simp, grind =] theorem basis_apply (l : DescPart) : basis K c Δ l = ket K c Δ l := by
  simp [basis, ket_def]

@[simp, grind =] theorem basis_repr_apply (x : Verma K c Δ) (l : DescPart) :
    (basis K c Δ).repr x l = x.toFinsupp l := by simp [basis]

/-- `Verma K c Δ` is a free `K`-module. -/
instance instModuleFree : Module.Free K (Verma K c Δ) := Module.Free.of_basis (basis K c Δ)

/-- Over a nontrivial commutative ring, every PBW basis vector `|l⟩` is nonzero. -/
theorem ket_ne_zero [Nontrivial K] (l : DescPart) : ket K c Δ l ≠ 0 := fun h ↦
  (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg (fun y : Verma K c Δ ↦ y.toFinsupp l) h)

/-- Over a nontrivial commutative ring, `Verma K c Δ` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (Verma K c Δ) :=
  ⟨⟨vacuum K c Δ, 0, ket_ne_zero K c Δ DescPart.empty⟩⟩

variable {K c Δ}
private lemma toF_sum {ι : Type*} (s : Finset ι) (f : ι → Verma K c Δ) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum ((ofDescPartFinsupp K c Δ).symm.toAddMonoidHom) f s

private lemma supp_sum {v : Verma K c Δ} {F : DescPart → K → Verma K c Δ} {ν : DescPart}
    (hν : ν ∈ (v.toFinsupp.sum F).toFinsupp.support) :
    ∃ μ ∈ v.toFinsupp.support, ν ∈ (F μ (v.toFinsupp μ)).toFinsupp.support := by
  rw [Finsupp.sum, toF_sum] at hν; exact Finsupp.mem_support_finsetSum ν hν

private lemma mem_ket {s μ : DescPart} (h : μ ∈ (ket K c Δ s).toFinsupp.support) : μ = s :=
  Finset.mem_singleton.mp (Finsupp.support_single_subset (by simpa using h))

/-- Every element `x : Verma K c Δ` expands uniquely as a finite sum over `ket K c Δ l`. -/
theorem eq_sum_ket (x : Verma K c Δ) : x = x.toFinsupp.sum fun l r ↦ r • ket K c Δ l := by
  refine Verma.ext ?_; rw [Finsupp.sum, toF_sum]
  conv_lhs => rw [← Finsupp.sum_single x.toFinsupp, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Two `K`-linear maps out of `Verma K c Δ` are equal if they agree on all `ket K c Δ l`. -/
theorem linearMap_ext_ket {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : Verma K c Δ →ₗ[K] M} (h : ∀ l : DescPart, f (ket K c Δ l) = g (ket K c Δ l)) :
    f = g := (basis K c Δ).ext fun l ↦ by simpa using h l

private lemma lm_eq_supp {M : Type*} [AddCommMonoid M] [Module K M] (f g : Verma K c Δ →ₗ[K] M)
    (v : Verma K c Δ) (h : ∀ μ ∈ v.toFinsupp.support, f (ket K c Δ μ) = g (ket K c Δ μ)) :
    f v = g v := by
  rw [eq_sum_ket v]; simp only [map_finsuppSum, map_smul]
  exact Finsupp.sum_congr fun μ hμ ↦ congrArg _ (h μ hμ)
end LinearStructure

section VirasoroModes
variable {K : Type*} [CommRing K] {c Δ : K}

private noncomputable def LNeg (c Δ : K) (m : ℕ) (hm : 0 < m) (l : DescPart) : Verma K c Δ :=
  match hl : l.parts with
  | [] => ket K c Δ (DescPart.singleton m hm)
  | k :: _ => let hk : 0 < k := l.pos k (hl ▸ List.mem_cons_self)
    if hkm : k ≤ m then ket K c Δ (DescPart.cons m hm l fun a ha ↦ (hl ▸ List.mem_cons).mp ha
      |>.elim (· ▸ hkm) (fun h ↦ le_trans ((List.pairwise_cons.mp (hl ▸ l.sorted)).1 a h) hkm))
    else ((LNeg c Δ m hm l.tail).toFinsupp.sum fun μ r ↦ if hμ : μ.weight < l.weight then
      r • LNeg c Δ k hk μ else 0) + ((k : ℤ) - (m : ℤ)) • LNeg c Δ (m + k) (by omega) l.tail
termination_by l.weight
decreasing_by all_goals first | exact hμ | (have : l.weight = k + l.tail.weight := by
  { simp [DescPart.weight_def, DescPart.tail_parts, hl] }; omega)

private lemma wLNeg {m : ℕ} {hm : 0 < m} {l : DescPart} :
    ∀ μ ∈ (LNeg c Δ m hm l).toFinsupp.support, μ.weight = m + l.weight := by
  intro μ hμ; rw [LNeg] at hμ; split at hμ
  · rename_i heq; simp [mem_ket hμ, DescPart.weight_def, heq]
  · rename_i k _ heq; split_ifs at hμ; · rw [mem_ket hμ, DescPart.weight_cons]
    have hwl : l.weight = k + l.tail.weight := by simp [DescPart.weight_def, heq]
    rcases Finset.mem_union.mp (Finsupp.support_add hμ) with hsum | hz
    · rcases supp_sum hsum with ⟨ν, hν, hμν⟩; have := wLNeg ν hν
      simp only [show ν.weight < l.weight by omega, ↓reduceDIte] at hμν
      have := wLNeg μ (Finsupp.support_smul hμν); omega
    · rw [zsmul_toFinsupp, ← Int.cast_smul_eq_zsmul K] at hz
      have := wLNeg μ (Finsupp.support_smul hz); omega
termination_by l.weight
decreasing_by all_goals omega

private lemma LNeg_le (m : ℕ) (hm : 0 < m) (l : DescPart) (hl : ∀ a ∈ l.parts, a ≤ m) :
    LNeg c Δ m hm l = ket K c Δ (DescPart.cons m hm l hl) := by
  rcases l.eq_empty_or_cons with rfl | ⟨k, hk, ls, hls, rfl⟩; · rw [LNeg]; rfl
  have hkm : k ≤ m := hl k (by simp); rw [LNeg]; split; · rename_i h; simp at h
  rename_i _ _ h; simp only [DescPart.cons_parts, List.cons.injEq] at h
  rcases h with ⟨rfl, _⟩; split_ifs; rfl

private lemma LNeg_lt (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 0 < k) (ls : DescPart)
    (hls : ∀ a ∈ ls.parts, a ≤ k) (hmk : m < k) : LNeg c Δ m hm (DescPart.cons k hk ls hls) =
      ((LNeg c Δ m hm ls).toFinsupp.sum fun μ r ↦ r • LNeg c Δ k hk μ) +
        ((k : ℤ) - (m : ℤ)) • LNeg c Δ (m + k) (by omega) ls := by
  conv_lhs => rw [LNeg]
  split; · rename_i h; simp at h
  rename_i _ _ h; simp only [DescPart.cons_parts, List.cons.injEq] at h
  rcases h with ⟨rfl, _⟩; split_ifs; · omega
  simp only [DescPart.tail_cons]; refine congrArg (· + _) (Finsupp.sum_congr fun μ hμ ↦ ?_)
  have := wLNeg (c := c) (Δ := Δ) μ hμ
  simp only [show μ.weight < (DescPart.cons k hk ls hls).weight by rw [DescPart.weight_cons]; omega,
    ↓reduceDIte]

variable [Algebra ℚ K]
private noncomputable def LPos (c Δ : K) (n : ℕ) (hn : 0 < n) (l : DescPart) : Verma K c Δ :=
  match hl : l.parts with
  | [] => 0
  | k :: _ => let hk : 0 < k := l.pos k (hl ▸ List.mem_cons_self)
    let mid := if _ : k < n then LPos c Δ (n - k) (by omega) l.tail else if _ : n < k then
      LNeg c Δ (k - n) (by omega) l.tail else (Δ + (l.tail.weight : K)) • ket K c Δ l.tail
    ((LPos c Δ n hn l.tail).toFinsupp.sum fun μ r ↦ r • LNeg c Δ k hk μ) + ((n : ℤ) + (k : ℤ)) •
      mid + if n = k then (algebraMap ℚ K (centralCoeff (n : ℤ)) * c) • ket K c Δ l.tail else 0
termination_by l.weight
decreasing_by all_goals have : l.weight = k + l.tail.weight := by
  { simp [DescPart.weight_def, DescPart.tail_parts, hl] }; omega

private lemma wLPos {n : ℕ} {hn : 0 < n} {l : DescPart} :
    ∀ μ ∈ (LPos c Δ n hn l).toFinsupp.support, μ.weight + n = l.weight := by
  intro μ hμ; rw [LPos] at hμ; split at hμ; · simp at hμ
  rename_i k _ heq; have hk := l.pos k (heq ▸ List.mem_cons_self)
  have hwl : l.weight = k + l.tail.weight := by simp [DescPart.weight_def, heq]
  rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h12 | h3
  · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
    · rcases supp_sum h1 with ⟨ν, hν, hμν⟩; have := wLPos ν hν
      have := wLNeg (c := c) (Δ := Δ) μ (Finsupp.support_smul hμν); omega
    · rw [zsmul_toFinsupp, ← Int.cast_smul_eq_zsmul K] at h2
      have hmid := Finsupp.support_smul h2; split_ifs at hmid
      · have := wLPos μ hmid; omega
      · have := wLNeg (c := c) (Δ := Δ) μ hmid; omega
      · rw [mem_ket (Finsupp.support_smul hmid)]; omega
  · split_ifs at h3; · { rw [mem_ket (Finsupp.support_smul h3)]; omega }; · simp at h3
termination_by l.weight
decreasing_by all_goals omega

private noncomputable def LOpBasis (c Δ : K) (n : ℤ) (l : DescPart) : Verma K c Δ :=
  if _ : n = 0 then (Δ + (l.weight : K)) • ket K c Δ l
  else if _ : 0 < n then LPos c Δ n.toNat (by omega) l else LNeg c Δ (-n).toNat (by omega) l
variable (K c Δ)
/-- The Virasoro mode operator `L_n` (`n ∈ ℤ`) acting `K`-linearly on `Verma K c Δ`. -/
noncomputable def LOp (n : ℤ) : Verma K c Δ →ₗ[K] Verma K c Δ where
  toFun v := v.toFinsupp.sum fun l r ↦ r • LOpBasis c Δ n l
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])
  map_smul' r x := by
    rw [smul_toFinsupp, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_smul]; rfl

private lemma LOp_ket (n : ℤ) (l : DescPart) :
    LOp K c Δ n (ket K c Δ l) = LOpBasis c Δ n l := by simp [LOp, ket_toFinsupp]

/-- Action of `L_0` on the PBW basis vector `|l⟩`: `L_0 |l⟩ = (Δ + weight(l)) • |l⟩`. -/
@[simp, grind =] theorem LOp_zero_ket (l : DescPart) :
    LOp K c Δ 0 (ket K c Δ l) = (Δ + (l.weight : K)) • ket K c Δ l := by
  rw [LOp_ket, LOpBasis]; simp
variable {K c Δ}
private lemma LOp_neg (m : ℕ) (hm : 0 < m) (l : DescPart) :
    LOp K c Δ (-(m : ℤ)) (ket K c Δ l) = LNeg c Δ m hm l := by
  simp only [LOp_ket, LOpBasis, show (-(m : ℤ)) ≠ 0 by omega, ↓reduceDIte,
    show ¬ (0 : ℤ) < -(m : ℤ) by omega]; congr 1; simp

private lemma sum_LNeg (m : ℕ) (hm : 0 < m) (v : Verma K c Δ) :
    (v.toFinsupp.sum fun l r ↦ r • LNeg c Δ m hm l) = LOp K c Δ (-(m : ℤ)) v := by
  conv_rhs => rw [eq_sum_ket v, map_finsuppSum]
  exact Finsupp.sum_congr fun l _ ↦ by rw [map_smul, LOp_neg]

private lemma LOp_pos (n : ℕ) (hn : 0 < n) (l : DescPart) :
    LOp K c Δ (n : ℤ) (ket K c Δ l) = LPos c Δ n hn l := by
  simp only [LOp_ket, LOpBasis, show (n : ℤ) ≠ 0 by omega, ↓reduceDIte,
    show (0 : ℤ) < (n : ℤ) by omega, Int.toNat_natCast]
variable (K c Δ)
/-- Action of `L_{-m}` (`0 < m`) on the vacuum vector `|0⟩`. -/
@[simp, grind =] theorem LOp_neg_vacuum (m : ℕ) (hm : 0 < m) :
    LOp K c Δ (-(m : ℤ)) (vacuum K c Δ) = ket K c Δ (DescPart.singleton m hm) := by
  rw [vacuum_def, LOp_neg m hm, LNeg]; rfl

/-- Action of `L_{-m}` (`0 < m`) on `|l⟩` when every part of `l` is `≤ m`. -/
theorem LOp_neg_ket_cons (m : ℕ) (hm : 0 < m) (l : DescPart) (hl : ∀ a ∈ l.parts, a ≤ m) :
    LOp K c Δ (-(m : ℤ)) (ket K c Δ l) = ket K c Δ (DescPart.cons m hm l hl) := by
  rw [LOp_neg m hm, LNeg_le]

/-- Commutation reduction for `L_{-m}` (`0 < m`) on `|cons k ls⟩` when `m < k`. -/
theorem LOp_neg_ket_cons_of_lt (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 0 < k) (ls : DescPart)
    (hls : ∀ a ∈ ls.parts, a ≤ k) (hmk : m < k) : LOp K c Δ (-(m : ℤ))
      (ket K c Δ (DescPart.cons k hk ls hls)) = LOp K c Δ (-(k : ℤ)) (LOp K c Δ (-(m : ℤ))
        (ket K c Δ ls)) + ((k : ℤ) - (m : ℤ)) •
        LOp K c Δ (-((m + k : ℕ) : ℤ)) (ket K c Δ ls) := by
  rw [LOp_neg m hm, LNeg_lt m hm k hk ls hls hmk, ← LOp_neg m hm, ← LOp_neg (m + k) (by omega),
    sum_LNeg k hk]

/-- Positive Virasoro modes annihilate the vacuum vector: `L_n |0⟩ = 0` for `0 < n`. -/
@[simp, grind =] theorem LOp_pos_vacuum {n : ℤ} (hn : 0 < n) :
    LOp K c Δ n (vacuum K c Δ) = 0 := by
  lift n to ℕ using le_of_lt hn; rw [vacuum_def, LOp_pos n (by omega), LPos]; rfl

/-- Recursive formula for `L_n` (`0 < n`) on `|cons k ls⟩`. -/
theorem LOp_pos_ket_cons (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 0 < k) (ls : DescPart)
    (hls : ∀ a ∈ ls.parts, a ≤ k) : LOp K c Δ (n : ℤ) (ket K c Δ (DescPart.cons k hk ls hls)) =
      LOp K c Δ (-(k : ℤ)) (LOp K c Δ (n : ℤ) (ket K c Δ ls)) +
        ((n : ℤ) + (k : ℤ)) • LOp K c Δ ((n : ℤ) - (k : ℤ)) (ket K c Δ ls) +
        if n = k then (algebraMap ℚ K (centralCoeff (n : ℤ)) * c) • ket K c Δ ls else 0 := by
  rw [LOp_pos n hn, LPos]; split; · rename_i h; simp at h
  rename_i _ _ h; simp only [DescPart.cons_parts, List.cons.injEq] at h; rcases h with ⟨rfl, _⟩
  simp only [DescPart.tail_cons, ← LOp_pos n hn ls, sum_LNeg k hk]; congr 1; congr 1; congr 1
  split_ifs
  · rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, LOp_pos]
  · rw [show (n : ℤ) - (k : ℤ) = -(((k - n : ℕ) : ℤ)) by omega, LOp_neg]
  · rw [show (n : ℤ) - (k : ℤ) = 0 by omega, LOp_zero_ket]

variable {K c Δ}
private lemma LOp_gt (x : ℤ) {k : ℕ} (hk : 0 < k) (hx : -(k : ℤ) < x) (ls : DescPart)
    (hls : ∀ a ∈ ls.parts, a ≤ k) : LOp K c Δ x (ket K c Δ (DescPart.cons k hk ls hls)) =
      LOp K c Δ (-(k : ℤ)) (LOp K c Δ x (ket K c Δ ls)) + (x + (k : ℤ)) • LOp K c Δ (x - k)
        (ket K c Δ ls) + if x = k then (algebraMap ℚ K (centralCoeff x) * c) • ket K c Δ ls else
        0 := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · lift (-x) to ℕ using (by omega) with a ha
    rw [show x = -(a : ℤ) by omega, ite_eq_right_iff.mpr (fun (h : -(a : ℤ) = k) ↦ by omega),
      add_zero, show -(a : ℤ) + k = k - a by ring, show -(a : ℤ) - k = -((a + k : ℕ) : ℤ) by
      omega]; exact LOp_neg_ket_cons_of_lt K c Δ a (by omega) k hk ls hls (by omega)
  · rw [ite_eq_right_iff.mpr (fun (h : (0 : ℤ) = k) ↦ by omega), add_zero, zero_add, zero_sub,
      LOp_zero_ket, LOp_zero_ket, map_smul, LOp_neg_ket_cons K c Δ k hk ls hls,
      ← Int.cast_smul_eq_zsmul K (k : ℤ), ← add_smul, DescPart.weight_cons, Nat.cast_add]
    congr 1; push_cast; ring
  · lift x to ℕ using le_of_lt hx0 with n hn; simp only [Int.ofNat_inj]
    exact LOp_pos_ket_cons K c Δ n (by omega) k hk ls hls

private lemma wLOp {n : ℤ} {l μ : DescPart}
    (hμ : μ ∈ (LOp K c Δ n (ket K c Δ l)).toFinsupp.support) : (μ.weight : ℤ) + n = l.weight := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [show n = -(((-n).toNat : ℤ)) by omega, LOp_neg (-n).toNat (by omega)] at hμ
    have := wLNeg (c := c) (Δ := Δ) μ hμ; omega
  · rw [LOp_zero_ket] at hμ; rw [mem_ket (Finsupp.support_smul hμ)]; omega
  · lift n to ℕ using le_of_lt hn; rw [LOp_pos n (by omega)] at hμ
    have := wLPos (c := c) (Δ := Δ) μ hμ; omega

private noncomputable abbrev virRHS (m n : ℤ) (v : Verma K c Δ) : Verma K c Δ :=
  (m - n) • LOp K c Δ (m + n) v +
    if m + n = 0 then (algebraMap ℚ K (centralCoeff m) * c) • v else 0

private lemma vir_swap (m n : ℤ) (v : Verma K c Δ) : virRHS m n v = -virRHS n m v := by
  simp only [virRHS, add_comm n m]; split_ifs with h
  · simp only [eq_neg_of_add_eq_zero_left h, centralCoeff_neg, map_neg, neg_mul,
      ← Int.cast_smul_eq_zsmul K]; push_cast; module
  · simp only [← Int.cast_smul_eq_zsmul K]; push_cast; module

private lemma vir_supp (m n : ℤ) (v : Verma K c Δ) (h : ∀ μ ∈ v.toFinsupp.support,
    LOp K c Δ m (LOp K c Δ n (ket K c Δ μ)) - LOp K c Δ n (LOp K c Δ m (ket K c Δ μ)) =
      virRHS m n (ket K c Δ μ)) :
    LOp K c Δ m (LOp K c Δ n v) - LOp K c Δ n (LOp K c Δ m v) = virRHS m n v := by
  have hg := lm_eq_supp ((LOp K c Δ m).comp (LOp K c Δ n) - (LOp K c Δ n).comp (LOp K c Δ m))
    ((m - n) • LOp K c Δ (m + n) + (if m + n = 0 then algebraMap ℚ K (centralCoeff m) * c else
      0) • LinearMap.id) v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hg; simp only [virRHS, ite_smul, zero_smul] at hg ⊢; exact hg h

private lemma vir_zero (n : ℤ) (v : Verma K c Δ) :
    LOp K c Δ 0 (LOp K c Δ n v) - LOp K c Δ n (LOp K c Δ 0 v) = virRHS 0 n v := by
  refine vir_supp 0 n v fun l _ ↦ ?_
  have hL0 : LOp K c Δ 0 (LOp K c Δ n (ket K c Δ l)) =
      (Δ + (l.weight : K) - (n : K)) • LOp K c Δ n (ket K c Δ l) :=
    lm_eq_supp (LOp K c Δ 0) ((Δ + (l.weight : K) - (n : K)) • LinearMap.id) _ fun μ hμ ↦ by
      have hw : (μ.weight : K) + (n : K) = (l.weight : K) := by
        simpa using congrArg (Int.cast (R := K)) (wLOp hμ)
      simp only [LOp_zero_ket, LinearMap.smul_apply, LinearMap.id_apply, eq_sub_iff_add_eq.mpr hw]
      congr 1; ring
  simp only [virRHS, zero_sub, zero_add, centralCoeff_zero, map_zero, zero_mul, zero_smul,
    ite_self, add_zero, hL0, LOp_zero_ket, map_smul, ← sub_smul, ← Int.cast_smul_eq_zsmul K]
  congr 1; push_cast; ring

private lemma cjac (m n k : ℤ) (h : m + n + k = 0) (v : Verma K c Δ) :
    (n - k) • ((algebraMap ℚ K (centralCoeff m) * c) • v) + (k - m) • ((algebraMap ℚ K
      (centralCoeff n) * c) • v) + (m - n) • ((algebraMap ℚ K (centralCoeff k) * c) • v) = 0 := by
  have hq := congrArg (algebraMap ℚ K) (centralCoeff_jacobi h)
  simp only [map_add, map_mul, map_sub, map_intCast, map_zero] at hq
  simp only [← Int.cast_smul_eq_zsmul K, smul_smul, ← add_smul]; push_cast
  simp only [← mul_assoc, ← add_mul, hq, zero_mul, zero_smul]

private lemma vir_le {l : DescPart} {a : ℕ} (ha : 0 < a) (hle : ∀ x ∈ l.parts, x ≤ a)
    {n : ℤ} (han : -(a : ℤ) ≤ n) : LOp K c Δ (-(a : ℤ)) (LOp K c Δ n (ket K c Δ l)) -
      LOp K c Δ n (LOp K c Δ (-(a : ℤ)) (ket K c Δ l)) = virRHS (-(a : ℤ)) n (ket K c Δ l) := by
  rcases eq_or_lt_of_le han with rfl | han'
  · simp [virRHS, show -(a : ℤ) + -(a : ℤ) ≠ 0 by omega]
  · rw [LOp_neg_ket_cons K c Δ a ha _ hle, LOp_gt n ha han' l hle, virRHS]
    simp only [show -(a : ℤ) + n = n - (a : ℤ) by ring, show n - (a : ℤ) = 0 ↔ n = a by omega]
    by_cases hna : n = a
    · simp only [hna, ↓reduceIte, centralCoeff_neg, map_neg, neg_mul, neg_smul,
        ← Int.cast_smul_eq_zsmul K]; push_cast; module
    · simp only [hna, ↓reduceIte, add_zero, ← Int.cast_smul_eq_zsmul K]; push_cast; module

private lemma comm_aux (l : DescPart) (m n : ℤ) : LOp K c Δ m (LOp K c Δ n (ket K c Δ l)) -
    LOp K c Δ n (LOp K c Δ m (ket K c Δ l)) = virRHS m n (ket K c Δ l) := by
  have hIH : ∀ v : Verma K c Δ, (∀ μ ∈ v.toFinsupp.support, μ.weight < l.weight) → ∀ m' n',
      LOp K c Δ m' (LOp K c Δ n' v) - LOp K c Δ n' (LOp K c Δ m' v) = virRHS m' n' v :=
    fun v hv m' n' ↦ vir_supp m' n' v fun μ hμ ↦
      have : μ.weight < l.weight := hv μ hμ; comm_aux μ m' n'
  suffices hle : ∀ m n : ℤ, m ≤ n → LOp K c Δ m (LOp K c Δ n (ket K c Δ l)) -
      LOp K c Δ n (LOp K c Δ m (ket K c Δ l)) = virRHS m n (ket K c Δ l) from (le_total m n).elim
    (hle m n) fun hnm ↦ by rw [← neg_sub (LOp K c Δ n _), hle n m hnm, ← vir_swap]
  intro m n hmn; by_cases hm0 : m = 0; · subst hm0; exact vir_zero n (ket K c Δ l)
  by_cases hn0 : n = 0; · subst hn0; rw [← neg_sub (LOp K c Δ 0 _), vir_zero, ← vir_swap]
  by_cases hm_neg : m < 0 ∧ ∀ x ∈ l.parts, (x : ℤ) ≤ -m
  · lift (-m) to ℕ using (by omega) with a ha; rw [show m = -(a : ℤ) by omega] at hmn ⊢
    exact vir_le (by omega) (fun x hx ↦ by have := hm_neg.2 x hx; omega) hmn
  rcases l.eq_empty_or_cons with rfl | ⟨k, hk, ls, hls, rfl⟩
  · have hm : 0 < m := by by_contra h; exact hm_neg ⟨by omega, by simp⟩
    simp only [virRHS, ← vacuum_def, LOp_pos_vacuum K c Δ hm, LOp_pos_vacuum K c Δ
      (by omega : 0 < n), LOp_pos_vacuum K c Δ (by omega : 0 < m + n), map_zero, sub_self,
      smul_zero, zero_add]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
  · have hmk' : -(k : ℤ) < m := by
      by_contra h; exact hm_neg ⟨by omega, fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'; · omega
        · exact le_trans (Int.ofNat_le.mpr (hls x hx')) (by omega)⟩
    have hnk' : -(k : ℤ) < n := by omega
    have hls_w : ∀ μ ∈ (ket K c Δ ls).toFinsupp.support,
        μ.weight < (DescPart.cons k hk ls hls).weight := fun _ hμ ↦ by
      rw [mem_ket hμ, DescPart.weight_cons]; omega
    have hL_w : ∀ {x : ℤ}, -(k : ℤ) < x → ∀ μ ∈ (LOp K c Δ x (ket K c Δ ls)).toFinsupp.support,
        μ.weight < (DescPart.cons k hk ls hls).weight := fun hx _ hμ ↦ by
      have := wLOp hμ; rw [DescPart.weight_cons]; omega
    have h1 := hIH _ (hL_w hnk') m (-(k : ℤ)); have h2 := hIH _ (hL_w hmk') n (-(k : ℤ))
    have hLk_mn : LOp K c Δ (-(k : ℤ)) (LOp K c Δ (m + n) (ket K c Δ ls)) =
        LOp K c Δ (m + n) (ket K c Δ (DescPart.cons k hk ls hls)) - ((m + n) + (k : ℤ)) •
          LOp K c Δ ((m + n) - (k : ℤ)) (ket K c Δ ls) - if m + n = k then
          (algebraMap ℚ K (centralCoeff (m + n)) * c) • ket K c Δ ls else 0 := by
      by_cases hgt : -(k : ℤ) < m + n; · rw [LOp_gt (m + n) hk hgt ls hls]; abel
      have hc := hIH _ hls_w (-(k : ℤ)) (m + n)
      rw [virRHS, ite_eq_right_iff.mpr (fun (h : -(k : ℤ) + (m + n) = 0) ↦ by omega), add_zero]
        at hc
      rw [ite_eq_right_iff.mpr (fun (h : m + n = k) ↦ by omega), sub_zero, eq_add_of_sub_eq' hc,
        ← LOp_neg_ket_cons K c Δ k hk ls hls, show -(k : ℤ) - (m + n) = -(m + n + k) by ring,
        show -(k : ℤ) + (m + n) = m + n - k by ring, neg_smul]; abel
    simp only [virRHS, show m - -(k : ℤ) = m + k by ring, show m + -(k : ℤ) = m - k by ring,
      show n - -(k : ℤ) = n + k by ring, show n + -(k : ℤ) = n - k by ring,
      show m - (k : ℤ) = 0 ↔ m = k by omega, show n - (k : ℤ) = 0 ↔ n = k by omega] at h1 h2
    rw [LOp_gt n hk hnk' ls hls, LOp_gt m hk hmk' ls hls]
    simp only [map_add, map_zsmul, apply_ite (LOp K c Δ _), LinearMap.map_zero, map_smul]
    rw [eq_add_of_sub_eq' h1, eq_add_of_sub_eq' h2, eq_add_of_sub_eq' (hIH _ hls_w m n)]
    simp only [virRHS, map_add, map_zsmul, apply_ite (LOp K c Δ _), LinearMap.map_zero, map_smul,
      LOp_neg_ket_cons K c Δ k hk ls hls, hLk_mn, eq_add_of_sub_eq' (hIH _ hls_w m (n - k)),
      eq_add_of_sub_eq' (hIH _ hls_w n (m - k)), show m + (n - (k : ℤ)) = m + n - k by ring,
      show n + (m - (k : ℤ)) = m + n - k by ring, show m + n - (k : ℤ) = 0 ↔ m + n = k by omega]
    by_cases habk : m + n = k
    · have hmnk : (k : K) = (m : K) + n := by
        rw [← Int.cast_natCast (R := K) k, ← habk]; push_cast; rfl
      have hjac := cjac m n (-(k : ℤ)) (by omega) (ket K c Δ ls)
      simp only [habk, ↓reduceIte, show centralCoeff (k : ℤ) = -centralCoeff (-(k : ℤ)) by
        rw [centralCoeff_neg, neg_neg], map_neg, neg_mul, neg_smul,
        ← Int.cast_smul_eq_zsmul K] at hjac ⊢
      rw [← sub_eq_zero, ← hjac]; push_cast; rw [hmnk]; module
    · simp only [habk, ↓reduceIte, sub_zero, add_zero, ← Int.cast_smul_eq_zsmul K]; push_cast
      module
termination_by l.weight

variable (K c Δ)
/-- Virasoro commutation relation on `Verma K c Δ`:
`[L_m, L_n] = (m - n) • L_{m + n} + δ_{m + n, 0} (centralCoeff m * c) • id`. -/
theorem LOp_comm (m n : ℤ) (v : Verma K c Δ) :
    LOp K c Δ m (LOp K c Δ n v) - LOp K c Δ n (LOp K c Δ m v) = (m - n) • LOp K c Δ (m + n) v +
      if m + n = 0 then (algebraMap ℚ K (centralCoeff m) * c) • v else 0 :=
  vir_supp m n v fun l _ ↦ comm_aux l m n
end VirasoroModes

section LieModuleStructure
variable {K : Type*} [CommRing K] [Algebra ℚ K] {c Δ : K}

/-- Bracket action of `LieAlgebra.Virasoro K` on `Verma K c Δ` (`d_n ↦ -LOp n`, `C ↦ c • id`). -/
noncomputable instance instBracket : Bracket (Virasoro K) (Verma K c Δ) where
  bracket x v := x.mode.sum (fun n a ↦ (-a) • LOp K c Δ n v) + (x.central * c) • v

private lemma br_def (x : Virasoro K) (v : Verma K c Δ) :
    ⁅x, v⁆ = x.mode.sum (fun n a ↦ (-a) • LOp K c Δ n v) + (x.central * c) • v := rfl

private lemma br_addL (x y : Virasoro K) (v : Verma K c Δ) : ⁅x + y, v⁆ = ⁅x, v⁆ + ⁅y, v⁆ := by
  simp only [br_def, add_mode, add_central]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [neg_add, add_smul]),
    add_mul, add_smul]; abel

private lemma br_addR (x : Virasoro K) (u v : Verma K c Δ) : ⁅x, u + v⁆ = ⁅x, u⁆ + ⁅x, v⁆ := by
  simp only [br_def, map_add, smul_add, Finsupp.sum_add]; abel

private lemma br_smulL (r : K) (x : Virasoro K) (v : Verma K c Δ) : ⁅r • x, v⁆ = r • ⁅x, v⁆ := by
  simp only [br_def, smul_mode, smul_central, Finsupp.smul_sum, smul_add]; congr 1
  · rw [Finsupp.sum_smul_index' (g := x.mode) (fun _ ↦ by simp)]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, ← mul_neg, mul_smul]
  · rw [smul_eq_mul, mul_assoc, smul_smul]

private lemma br_smulR (r : K) (x : Virasoro K) (v : Verma K c Δ) : ⁅x, r • v⁆ = r • ⁅x, v⁆ := by
  simp only [br_def, map_smul, smul_add, Finsupp.smul_sum]
  exact congrArg₂ (· + ·) (Finsupp.sum_congr fun _ _ ↦ smul_comm _ _ _) (smul_comm _ _ _)

private lemma br_d (n : ℤ) (v : Verma K c Δ) : ⁅d K n, v⁆ = -LOp K c Δ n v := by simp [br_def]

private lemma br_c (v : Verma K c Δ) : ⁅Virasoro.c K, v⁆ = c • v := by simp [br_def]

private lemma br_leibniz (x y : Virasoro K) (v : Verma K c Δ) :
    ⁅x, ⁅y, v⁆⁆ = ⁅⁅x, y⁆, v⁆ + ⁅y, ⁅x, v⁆⁆ := by
  let actL (z : Virasoro K) : Verma K c Δ →ₗ[K] Verma K c Δ :=
    ⟨⟨(⁅z, ·⁆), br_addR z⟩, (br_smulR · z)⟩
  let actR (u : Verma K c Δ) : Virasoro K →ₗ[K] Verma K c Δ :=
    ⟨⟨(⁅·, u⁆), (br_addL · · u)⟩, (br_smulL · · u)⟩
  have h0L : ∀ u : Verma K c Δ, ⁅(0 : Virasoro K), u⁆ = 0 := fun u ↦ (actR u).map_zero
  let adR : Virasoro K →ₗ[K] Virasoro K := ⟨⟨(⁅·, y⁆), (add_lie · · y)⟩, (smul_lie · · y)⟩
  suffices actR ⁅y, v⁆ = (actR v).comp adR + (actL y).comp (actR v) from
    LinearMap.congr_fun this x
  refine linearMap_ext_d_c (fun a ↦ ?_)
    (by simp [actL, actR, adR, br_c, lie_c_left, h0L, br_smulR])
  let adLa : Virasoro K →ₗ[K] Virasoro K :=
    ⟨⟨(⁅d K a, ·⁆), lie_add (d K a)⟩, fun r w ↦ LieAlgebra.lie_smul r (d K a) w⟩
  suffices (actL (d K a)).comp (actR v) = (actR v).comp adLa + actR ⁅d K a, v⁆ from
    LinearMap.congr_fun this y
  refine linearMap_ext_d_c (fun b ↦ ?_)
    (by simp [actL, actR, adLa, br_c, lie_c_right, h0L, br_smulR])
  dsimp [actL, actR, adLa]
  rw [br_d a, br_d b, br_d b, br_d a, map_neg, map_neg, neg_neg, neg_neg, lie_d K a b, br_addL]
  have h1 : ⁅(b - a) • d K (a + b), v⁆ = (a - b) • LOp K c Δ (a + b) v := by
    rw [← Int.cast_smul_eq_zsmul K, br_smulL, br_d, smul_neg, Int.cast_smul_eq_zsmul, ← neg_smul,
      neg_sub]
  have h2 : ⁅if a + b = 0 then algebraMap ℚ K (centralCoeff a) • Virasoro.c K else 0, v⁆ =
      if a + b = 0 then (algebraMap ℚ K (centralCoeff a) * c) • v else 0 := by
    split_ifs <;> simp [br_c, br_smulL, h0L, smul_smul]
  rw [h1, h2, eq_add_of_sub_eq' (LOp_comm K c Δ a b v)]; abel

/-- `LieRingModule` structure for `LieAlgebra.Virasoro K` acting on `Verma K c Δ`. -/
noncomputable instance instLieRingModule : LieRingModule (Virasoro K) (Verma K c Δ) where
  add_lie := by exact br_addL
  lie_add := by exact br_addR
  leibniz_lie := by exact br_leibniz

/-- `LieModule K` structure for `LieAlgebra.Virasoro K` acting on `Verma K c Δ`. -/
noncomputable instance instLieModule : LieModule K (Virasoro K) (Verma K c Δ) where
  smul_lie := by exact br_smulL
  lie_smul := by exact br_smulR

variable (K c Δ)
@[simp, grind =] theorem lie_c_apply (v : Verma K c Δ) : ⁅Virasoro.c K, v⁆ = c • v := br_c v

@[simp, grind =] theorem lie_d_apply (n : ℤ) (v : Verma K c Δ) :
    ⁅d K n, v⁆ = -LOp K c Δ n v := br_d n v

@[simp, grind =] theorem lie_L_apply (n : ℤ) (v : Verma K c Δ) : ⁅L K n, v⁆ = LOp K c Δ n v := by
  rw [L_def, neg_lie, lie_d_apply, neg_neg]

/-- Action of `L_0` on a PBW basis vector `Verma.basis K c Δ l`. -/
theorem lie_L_zero_apply_basis (l : DescPart) : ⁅L K 0, basis K c Δ l⁆ =
    (Δ + (l.weight : K)) • basis K c Δ l := by rw [lie_L_apply, basis_apply, LOp_zero_ket]

/-- Positive Virasoro modes annihilate the vacuum vector. -/
theorem lie_L_pos_vacuum {n : ℤ} (hn : 0 < n) : ⁅L K n, vacuum K c Δ⁆ = 0 := by
  rw [lie_L_apply, LOp_pos_vacuum K c Δ hn]

/-- Action of `L_{-m}` (`0 < m`) on `Verma.basis K c Δ l` when every part of `l` is `≤ m`. -/
theorem lie_L_neg_basis_cons (m : ℕ) (hm : 0 < m) (l : DescPart) (hl : ∀ a ∈ l.parts, a ≤ m) :
    ⁅L K (-(m : ℤ)), basis K c Δ l⁆ = basis K c Δ (DescPart.cons m hm l hl) := by
  rw [lie_L_apply, basis_apply, basis_apply, LOp_neg_ket_cons K c Δ m hm l hl]

end LieModuleStructure

/-! ### 3. Kac--Shapovalov Bilinear Form and Gram Matrix -/

section Shapovalov
variable (K : Type*) [CommRing K] (c Δ : K)

/-- Highest-weight projection `Verma K c Δ →ₗ[K] K`, extracting the coefficient of `vacuum`. -/
noncomputable def hwCoeff : Verma K c Δ →ₗ[K] K where
  toFun v := v.toFinsupp DescPart.empty; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem hwCoeff_apply (v : Verma K c Δ) :
    hwCoeff K c Δ v = v.toFinsupp DescPart.empty := by rfl

/-- The highest-weight projection of the vacuum vector equals `1`. -/
theorem hwCoeff_vacuum : hwCoeff K c Δ (vacuum K c Δ) = 1 := by simp [vacuum_def]

/-- The highest-weight projection of `|l⟩` is `1` if `l = empty` and `0` otherwise. -/
theorem hwCoeff_ket (l : DescPart) :
    hwCoeff K c Δ (ket K c Δ l) = if l = DescPart.empty then 1 else 0 := by
  simp [Finsupp.single_apply]

/-- Any vector supported solely on strictly positive weights has `hwCoeff = 0`. -/
theorem hwCoeff_eq_zero_of_pos_weight {v : Verma K c Δ}
    (hv : ∀ μ ∈ v.toFinsupp.support, 0 < μ.weight) : hwCoeff K c Δ v = 0 := by
  rw [hwCoeff_apply, ← Finsupp.notMem_support_iff]; exact fun h ↦ by have := hv _ h; simp at this

variable [Algebra ℚ K]
/-- Iterated positive mode operator `L_{k_r} ∘ ⋯ ∘ L_{k_1}` for `l = [k_1, …, k_r]`. -/
noncomputable def applyRevPos (l : DescPart) : Verma K c Δ →ₗ[K] Verma K c Δ :=
  l.parts.foldl (fun T (k : ℕ) ↦ (LOp K c Δ (k : ℤ)).comp T) LinearMap.id

theorem applyRevPos_def (l : DescPart) : applyRevPos K c Δ l =
    l.parts.foldl (fun T (k : ℕ) ↦ (LOp K c Δ (k : ℤ)).comp T) LinearMap.id := by rfl

@[simp, grind =] theorem applyRevPos_empty :
    applyRevPos K c Δ DescPart.empty = LinearMap.id := by rfl

private lemma foldl_comp (ks : List ℕ) (T : Verma K c Δ →ₗ[K] Verma K c Δ) :
    ks.foldl (fun S (k : ℕ) ↦ (LOp K c Δ (k : ℤ)).comp S) T =
      (ks.foldl (fun S (k : ℕ) ↦ (LOp K c Δ (k : ℤ)).comp S) LinearMap.id).comp T := by
  induction ks generalizing T with | nil => rfl | cons k ks ih =>
    simp only [List.foldl_cons, LinearMap.comp_id]
    rw [ih _, ih (LOp _ _ _ _), LinearMap.comp_assoc]

@[simp, grind =] theorem applyRevPos_cons (k : ℕ) (hk : 0 < k) (ls : DescPart)
    (hls : ∀ a ∈ ls.parts, a ≤ k) (v : Verma K c Δ) : applyRevPos K c Δ
      (DescPart.cons k hk ls hls) v = applyRevPos K c Δ ls (LOp K c Δ (k : ℤ) v) := by
  rw [applyRevPos_def, DescPart.cons_parts, List.foldl_cons, LinearMap.comp_id, foldl_comp]; rfl

private lemma wRevPos : ∀ (ks : List ℕ) (l μ : DescPart), μ ∈ (ks.foldl (fun S (k : ℕ) ↦
    (LOp K c Δ (k : ℤ)).comp S) LinearMap.id (ket K c Δ l)).toFinsupp.support →
    μ.weight + ks.sum = l.weight := by
  intro ks; induction ks with
  | nil => intro l μ hμ; rw [mem_ket (K := K) (c := c) (Δ := Δ) (μ := μ) (by simpa using hμ)]; simp
  | cons k ks ih =>
    intro l μ hμ; simp only [List.foldl_cons, LinearMap.comp_id] at hμ
    rw [foldl_comp, LinearMap.comp_apply, eq_sum_ket (LOp K c Δ _ _), map_finsuppSum] at hμ
    rcases supp_sum hμ with ⟨ν, hν, hμν⟩; rw [map_smul] at hμν
    have := ih ν μ (Finsupp.support_smul hμν); have := wLOp hν; simp only [List.sum_cons]; omega

/-- The Kac--Shapovalov contravariant bilinear pairing on `Verma K c Δ`. -/
noncomputable def shapovalovPairing : Verma K c Δ →ₗ[K] Verma K c Δ →ₗ[K] K := LinearMap.mk₂ K
  (fun u v ↦ u.toFinsupp.sum fun l r ↦ r * hwCoeff K c Δ (applyRevPos K c Δ l v))
  (fun _ _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_mul]))
  (fun r u v ↦ by rw [smul_toFinsupp, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
                  exact Finsupp.sum_congr fun _ _ ↦ by simp [smul_eq_mul, mul_assoc])
  (fun _ _ _ ↦ by simp only [map_add, mul_add, Finsupp.sum_add])
  (fun r u v ↦ by simp only [map_smul, smul_eq_mul, Finsupp.mul_sum]
                  exact Finsupp.sum_congr fun _ _ ↦ by ring)

@[simp, grind =] theorem shapovalovPairing_ket_left (l : DescPart) (v : Verma K c Δ) :
    shapovalovPairing K c Δ (ket K c Δ l) v = hwCoeff K c Δ (applyRevPos K c Δ l v) := by
  simp [shapovalovPairing]

@[simp, grind =] theorem shapovalovPairing_vacuum_vacuum :
    shapovalovPairing K c Δ (vacuum K c Δ) (vacuum K c Δ) = 1 := by
  rw [vacuum_def, shapovalovPairing_ket_left, applyRevPos_empty, LinearMap.id_apply, ← vacuum_def,
    hwCoeff_vacuum]

/-- Weight-space orthogonality: PBW basis vectors of distinct weights are orthogonal. -/
theorem shapovalovPairing_ket_eq_zero_of_ne_weight {l₁ l₂ : DescPart} (h : l₁.weight ≠ l₂.weight) :
    shapovalovPairing K c Δ (ket K c Δ l₁) (ket K c Δ l₂) = 0 := by
  rw [shapovalovPairing_ket_left]; refine hwCoeff_eq_zero_of_pos_weight K c Δ fun μ hμ ↦ ?_
  have hw := wRevPos K c Δ l₁.parts l₂ μ hμ; rw [← DescPart.weight_def] at hw; by_contra h0; omega

variable {K c Δ}
private lemma sp_supp (u v : Verma K c Δ) (h : ∀ μ ∈ u.toFinsupp.support,
    ∀ ν ∈ v.toFinsupp.support, shapovalovPairing K c Δ (ket K c Δ μ) (ket K c Δ ν) =
      shapovalovPairing K c Δ (ket K c Δ ν) (ket K c Δ μ)) :
    shapovalovPairing K c Δ u v = shapovalovPairing K c Δ v u :=
  lm_eq_supp ((shapovalovPairing K c Δ).flip v) (shapovalovPairing K c Δ v) u fun μ hμ ↦
    lm_eq_supp (shapovalovPairing K c Δ (ket K c Δ μ)) ((shapovalovPairing K c Δ).flip
      (ket K c Δ μ)) v fun ν hν ↦ h μ hμ ν hν

private lemma sp_neg_supp (k : ℕ) (u v : Verma K c Δ) (h : ∀ μ ∈ u.toFinsupp.support,
    shapovalovPairing K c Δ (LOp K c Δ (-(k : ℤ)) (ket K c Δ μ)) v =
      shapovalovPairing K c Δ (ket K c Δ μ) (LOp K c Δ (k : ℤ) v)) : shapovalovPairing K c Δ
      (LOp K c Δ (-(k : ℤ)) u) v = shapovalovPairing K c Δ u (LOp K c Δ (k : ℤ) v) :=
  lm_eq_supp (((shapovalovPairing K c Δ).flip v).comp (LOp K c Δ (-(k : ℤ))))
    ((shapovalovPairing K c Δ).flip (LOp K c Δ (k : ℤ) v)) u h

private lemma sp_neg_aux (l : DescPart) (m : ℕ) (hm : 0 < m) (v : Verma K c Δ) :
    shapovalovPairing K c Δ (LOp K c Δ (-(m : ℤ)) (ket K c Δ l)) v =
      shapovalovPairing K c Δ (ket K c Δ l) (LOp K c Δ (m : ℤ) v) := by
  obtain rfl | ⟨k, hk, ls, hls, hleq⟩ := l.eq_empty_or_cons
  · rw [← vacuum_def, LOp_neg_vacuum K c Δ m hm, shapovalovPairing_ket_left,
      DescPart.singleton_def]; simp [vacuum_def]
  · by_cases hkm : k ≤ m
    · have hle : ∀ a ∈ (DescPart.cons k hk ls hls).parts, a ≤ m := fun a ha ↦
        (List.mem_cons.mp ha).elim (· ▸ hkm) (fun h ↦ le_trans (hls a h) hkm)
      rw [hleq, LOp_neg_ket_cons K c Δ m hm _ hle, shapovalovPairing_ket_left, applyRevPos_cons,
        shapovalovPairing_ket_left]
    · have hmk : m < k := by omega
      rw [hleq, LOp_neg_ket_cons_of_lt K c Δ m hm k hk ls hls hmk, map_add, map_zsmul,
        LinearMap.add_apply, LinearMap.smul_apply, sp_neg_supp k _ v (fun μ hμ ↦ by
          have := wLOp hμ; exact sp_neg_aux μ k hk v), sp_neg_aux ls m hm (LOp K c Δ (k : ℤ) v),
        sp_neg_aux ls (m + k) (by omega) v, ← map_zsmul, ← map_add, shapovalovPairing_ket_left,
        shapovalovPairing_ket_left, applyRevPos_cons]
      have hc := LOp_comm K c Δ (m : ℤ) (k : ℤ) v
      rw [ite_eq_right_iff.mpr (fun (h : (m : ℤ) + (k : ℤ) = 0) ↦ by omega), add_zero] at hc
      rw [show LOp K c Δ (m : ℤ) (LOp K c Δ (k : ℤ) v) + ((k : ℤ) - (m : ℤ)) •
          LOp K c Δ ((m + k : ℕ) : ℤ) v = LOp K c Δ (k : ℤ) (LOp K c Δ (m : ℤ) v) by
        rw [Nat.cast_add, eq_add_of_sub_eq' hc, add_assoc, ← add_smul]; simp [show ((m : ℤ) - k) +
          (k - m) = 0 by ring]]
termination_by l.weight
decreasing_by all_goals rw [hleq, DescPart.weight_cons]; omega

private lemma sp_neg_left (m : ℕ) (hm : 0 < m) (u v : Verma K c Δ) : shapovalovPairing K c Δ
    (LOp K c Δ (-(m : ℤ)) u) v = shapovalovPairing K c Δ u (LOp K c Δ (m : ℤ) v) :=
  sp_neg_supp m u v fun l _ ↦ sp_neg_aux l m hm v

private lemma sp_symm_ket (l₁ l₂ : DescPart) : shapovalovPairing K c Δ (ket K c Δ l₁)
    (ket K c Δ l₂) = shapovalovPairing K c Δ (ket K c Δ l₂) (ket K c Δ l₁) := by
  by_cases hw : l₁.weight ≠ l₂.weight
  · rw [shapovalovPairing_ket_eq_zero_of_ne_weight K c Δ hw,
      shapovalovPairing_ket_eq_zero_of_ne_weight K c Δ hw.symm]
  · push Not at hw
    have hsym : ∀ u v : Verma K c Δ, (∀ μ ∈ u.toFinsupp.support, μ.weight < l₁.weight) →
        shapovalovPairing K c Δ u v = shapovalovPairing K c Δ v u := fun u v hu ↦
      sp_supp u v fun μ hμ ν _ ↦ have : μ.weight < l₁.weight := hu μ hμ; sp_symm_ket μ ν
    rcases l₁.eq_empty_or_cons with rfl | ⟨a, ha, as, has', rfl⟩
    · obtain rfl := DescPart.weight_eq_zero_iff.mp hw.symm; rfl
    · rcases l₂.eq_empty_or_cons with rfl | ⟨b, hb, bs, hbs', rfl⟩; · simp at hw; omega
      simp only [DescPart.weight_cons] at hw; let ka := ket K c Δ as; let kb := ket K c Δ bs
      have has_lt : ∀ μ ∈ ka.toFinsupp.support, μ.weight < (DescPart.cons a ha as has').weight :=
        fun _ hμ ↦ by rw [mem_ket hμ, DescPart.weight_cons]; omega
      have hbs_lt : ∀ μ ∈ kb.toFinsupp.support, μ.weight < (DescPart.cons a ha as has').weight :=
        fun _ hμ ↦ by rw [mem_ket hμ, DescPart.weight_cons]; omega
      have hLbs_lt : ∀ μ ∈ (LOp K c Δ (a : ℤ) kb).toFinsupp.support,
          μ.weight < (DescPart.cons a ha as has').weight := fun μ hμ ↦ by
        have := wLOp hμ; rw [DescPart.weight_cons]; omega
      rw [← LOp_neg_ket_cons K c Δ a ha as has', ← LOp_neg_ket_cons K c Δ b hb bs hbs',
        sp_neg_left a ha, sp_neg_left b hb, eq_add_of_sub_eq' (LOp_comm K c Δ (a : ℤ) (-(b : ℤ))
        kb), eq_add_of_sub_eq' (LOp_comm K c Δ (b : ℤ) (-(a : ℤ)) ka)]
      simp only [map_add, map_zsmul]; refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
      · rw [hsym _ _ has_lt, sp_neg_left b hb, hsym _ _ hLbs_lt, ← sp_neg_left a ha,
          ← hsym _ _ hbs_lt]
      · rw [show (a : ℤ) - -(b : ℤ) = (b : ℤ) - -(a : ℤ) by ring]; congr 1
        rcases lt_trichotomy a b with hab | rfl | hba
        · rw [show (a : ℤ) + -(b : ℤ) = -(((b - a : ℕ) : ℤ)) by omega, show (b : ℤ) + -(a : ℤ) =
            ((b - a : ℕ) : ℤ) by omega, hsym _ _ has_lt, sp_neg_left (b - a) (by omega)]
        · simp only [add_neg_cancel, LOp_zero_ket, map_smul, smul_eq_mul, kb, ka]
          rw [show as.weight = bs.weight by omega, hsym _ _ has_lt]
        · rw [show (b : ℤ) + -(a : ℤ) = -(((a - b : ℕ) : ℤ)) by omega, show (a : ℤ) + -(b : ℤ) =
            ((a - b : ℕ) : ℤ) by omega, ← sp_neg_left (a - b) (by omega), ← hsym _ _ hbs_lt]
      · by_cases hab : a = b
        · subst hab; simp only [add_neg_cancel, ↓reduceIte, map_smul, smul_eq_mul]
          rw [hsym _ _ has_lt]
        · simp [show (a : ℤ) + -(b : ℤ) ≠ 0 by omega, show (b : ℤ) + -(a : ℤ) ≠ 0 by omega]
termination_by l₁.weight

variable (K c Δ)
/-- Symmetry of the Kac--Shapovalov pairing: `⟨u, v⟩ = ⟨v, u⟩`. -/
theorem shapovalovPairing_symm (u v : Verma K c Δ) :
    shapovalovPairing K c Δ u v = shapovalovPairing K c Δ v u := sp_supp u v fun μ _ ν _ ↦
  sp_symm_ket μ ν

/-- Contravariant invariance of the Kac--Shapovalov pairing: `⟨L_n u, v⟩ = ⟨u, L_{-n} v⟩`. -/
theorem shapovalovPairing_LOp_adj (n : ℤ) (u v : Verma K c Δ) : shapovalovPairing K c Δ
    (LOp K c Δ n u) v = shapovalovPairing K c Δ u (LOp K c Δ (-n) v) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · lift (-n) to ℕ using (by omega) with m hm; rw [show n = -(m : ℤ) by omega]
    exact sp_neg_left m (by omega) u v
  · rw [neg_zero]; refine lm_eq_supp (((shapovalovPairing K c Δ).flip v).comp (LOp K c Δ 0))
      ((shapovalovPairing K c Δ).flip (LOp K c Δ 0 v)) u fun l₁ _ ↦
      lm_eq_supp (shapovalovPairing K c Δ (LOp K c Δ 0 (ket K c Δ l₁)))
        ((shapovalovPairing K c Δ (ket K c Δ l₁)).comp (LOp K c Δ 0)) v fun l₂ _ ↦ ?_
    simp only [LinearMap.comp_apply, LOp_zero_ket, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hw : l₁.weight = l₂.weight; · rw [hw]
    simp [shapovalovPairing_ket_eq_zero_of_ne_weight K c Δ hw]
  · lift n to ℕ using le_of_lt hn with m hm
    rw [shapovalovPairing_symm, shapovalovPairing_symm K c Δ u, ← sp_neg_left m (by omega) v u]
variable {K c Δ}
/-- Contravariant invariance in terms of the Lie module action. -/
theorem shapovalovPairing_lie_L_adj (n : ℤ) (u v : Verma K c Δ) : shapovalovPairing K c Δ
    ⁅L K n, u⁆ v = shapovalovPairing K c Δ u ⁅L K (-n), v⁆ := by
  rw [lie_L_apply, lie_L_apply, shapovalovPairing_LOp_adj]
end Shapovalov
end Verma

section GramMatrix
variable (K : Type*) [CommRing K] [Algebra ℚ K] (c Δ : K)

/-- The level-`N` Kac--Shapovalov Gram matrix `G_N(c, Δ)` indexed by `Nat.Partition N`. -/
noncomputable def shapovalovMatrix (N : ℕ) : Matrix (Nat.Partition N) (Nat.Partition N) K :=
  Matrix.of fun p q ↦ Verma.shapovalovPairing K c Δ
    (Verma.ket K c Δ ((descPartLevelEquiv N).symm p).1)
    (Verma.ket K c Δ ((descPartLevelEquiv N).symm q).1)

theorem shapovalovMatrix_def (N : ℕ) : shapovalovMatrix K c Δ N = Matrix.of fun p q ↦
    Verma.shapovalovPairing K c Δ (Verma.ket K c Δ ((descPartLevelEquiv N).symm p).1)
      (Verma.ket K c Δ ((descPartLevelEquiv N).symm q).1) := by rfl

@[simp, grind =] theorem shapovalovMatrix_apply (N : ℕ) (p q : Nat.Partition N) :
    shapovalovMatrix K c Δ N p q = Verma.shapovalovPairing K c Δ
      (Verma.ket K c Δ ((descPartLevelEquiv N).symm p).1)
      (Verma.ket K c Δ ((descPartLevelEquiv N).symm q).1) := by rfl

/-- Symmetry of the Kac--Shapovalov Gram matrix at every level `N`. -/
theorem shapovalovMatrix_isSymm (N : ℕ) : (shapovalovMatrix K c Δ N).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ Verma.shapovalovPairing_symm K c Δ _ _

@[simp, grind =] theorem shapovalovMatrix_zero_eq_one : shapovalovMatrix K c Δ 0 = 1 := by
  ext p q; rw [Subsingleton.elim p default, Subsingleton.elim q default, Matrix.one_apply_eq,
    shapovalovMatrix_apply, dp_zero, ← Verma.vacuum_def, Verma.shapovalovPairing_vacuum_vacuum]

/-- At level `0`, the Kac--Shapovalov determinant equals `1`. -/
theorem det_shapovalovMatrix_zero : (shapovalovMatrix K c Δ 0).det = 1 := by simp

private lemma rev_single (k : ℕ) (hk : 0 < k) (v : Verma K c Δ) :
    Verma.applyRevPos K c Δ (DescPart.singleton k hk) v = Verma.LOp K c Δ (k : ℤ) v := by
  rw [DescPart.singleton_def, Verma.applyRevPos_cons, Verma.applyRevPos_empty, LinearMap.id_apply]

private lemma L1_k1 : Verma.LOp K c Δ ((1 : ℕ) : ℤ)
    (Verma.ket K c Δ (DescPart.singleton 1 Nat.one_pos)) = (2 * Δ) • Verma.vacuum K c Δ := by
  rw [DescPart.singleton_def, Verma.LOp_pos_ket_cons K c Δ 1 Nat.one_pos, ← Verma.vacuum_def,
    Verma.LOp_pos_vacuum K c Δ (by omega), map_zero, zero_add, sub_self, Verma.vacuum_def,
    Verma.LOp_zero_ket, DescPart.weight_empty, Nat.cast_zero, add_zero, show centralCoeff
      ((1 : ℕ) : ℤ) = 0 from centralCoeff_one, map_zero, zero_mul, zero_smul, ite_self, add_zero,
    ← Int.cast_smul_eq_zsmul K, ← Verma.vacuum_def, smul_smul]; norm_num

private lemma p11 : Verma.shapovalovPairing K c Δ (Verma.ket K c Δ (DescPart.singleton 1
    Nat.one_pos)) (Verma.ket K c Δ (DescPart.singleton 1 Nat.one_pos)) = 2 * Δ := by
  rw [Verma.shapovalovPairing_ket_left, rev_single, L1_k1, map_smul, Verma.hwCoeff_vacuum]; simp

/-- At level `1`, every entry of the `1 × 1` Gram matrix equals `2 * Δ`. -/
theorem shapovalovMatrix_one_apply (p q : Nat.Partition 1) :
    shapovalovMatrix K c Δ 1 p q = 2 * Δ := by
  rw [shapovalovMatrix_apply, dp_single Nat.one_pos p (Nat.Partition.partition_one_parts p),
    dp_single Nat.one_pos q (Nat.Partition.partition_one_parts q), p11]

/-- At level `1`, the Kac--Shapovalov Gram matrix equals `(2 * Δ) • 1`. -/
theorem shapovalovMatrix_one_eq_smul : shapovalovMatrix K c Δ 1 =
    (2 * Δ) • (1 : Matrix (Nat.Partition 1) (Nat.Partition 1) K) := by
  ext p q; rw [Subsingleton.elim p default, Subsingleton.elim q default,
    shapovalovMatrix_one_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- At level `1`, the Kac--Shapovalov determinant equals `2 * Δ`. -/
theorem det_shapovalovMatrix_one : (shapovalovMatrix K c Δ 1).det = 2 * Δ := by
  rw [Matrix.det_unique, shapovalovMatrix_one_apply]

/-- Level-`2` Gram matrix entry at `([2], [2])`: `4 * Δ + (1 / 2) * c`. -/
theorem shapovalovMatrix_two_indiscrete_indiscrete : shapovalovMatrix K c Δ 2
    partitionTwoIndiscrete partitionTwoIndiscrete = 4 * Δ + algebraMap ℚ K (1 / 2) * c := by
  rw [shapovalovMatrix_apply, dp_single (by decide : 0 < 2) partitionTwoIndiscrete
      partitionTwoIndiscrete_parts, Verma.shapovalovPairing_ket_left, rev_single,
    DescPart.singleton_def, Verma.LOp_pos_ket_cons K c Δ 2 (by decide), ← Verma.vacuum_def,
    Verma.LOp_pos_vacuum K c Δ (by omega), map_zero, zero_add, sub_self, Verma.vacuum_def,
    Verma.LOp_zero_ket, DescPart.weight_empty, Nat.cast_zero, add_zero]
  simp only [↓reduceIte, show centralCoeff ((2 : ℕ) : ℤ) = 1 / 2 from centralCoeff_two, map_add,
    map_smul, ← Verma.vacuum_def, Verma.hwCoeff_vacuum, smul_eq_mul, mul_one,
    ← Int.cast_smul_eq_zsmul K]; norm_num

/-- Level-`2` Gram matrix entry at `([2], [1, 1])`: `6 * Δ`. -/
theorem shapovalovMatrix_two_indiscrete_ones :
    shapovalovMatrix K c Δ 2 partitionTwoIndiscrete partitionTwoOnes = 6 * Δ := by
  rw [shapovalovMatrix_apply, dp_single (by decide : 0 < 2) partitionTwoIndiscrete
      partitionTwoIndiscrete_parts, dp_two_ones, Verma.shapovalovPairing_ket_left,
    rev_single, Verma.LOp_pos_ket_cons K c Δ 2 (by decide)]
  have h21 : Verma.LOp K c Δ ((2 : ℕ) : ℤ)
      (Verma.ket K c Δ (DescPart.singleton 1 Nat.one_pos)) = 0 := by
    rw [DescPart.singleton_def, Verma.LOp_pos_ket_cons K c Δ 2 (by decide), ← Verma.vacuum_def,
      Verma.LOp_pos_vacuum K c Δ (by omega), map_zero, zero_add,
      show ((2 : ℕ) : ℤ) - (1 : ℕ) = 1 by norm_num, Verma.LOp_pos_vacuum K c Δ (by omega)]; simp
  rw [h21, map_zero, zero_add]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero,
    show ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by norm_num, L1_k1, map_smul,
    Verma.hwCoeff_vacuum, ← Int.cast_smul_eq_zsmul K, smul_eq_mul]; norm_num; ring

/-- Level-`2` Gram matrix entry at `([1, 1], [2])`: `6 * Δ`. -/
theorem shapovalovMatrix_two_ones_indiscrete :
    shapovalovMatrix K c Δ 2 partitionTwoOnes partitionTwoIndiscrete = 6 * Δ := by
  rw [(shapovalovMatrix_isSymm K c Δ 2).apply, shapovalovMatrix_two_indiscrete_ones]

/-- Level-`2` Gram matrix entry at `([1, 1], [1, 1])`: `4 * Δ * (2 * Δ + 1)`. -/
theorem shapovalovMatrix_two_ones_ones :
    shapovalovMatrix K c Δ 2 partitionTwoOnes partitionTwoOnes = 4 * Δ * (2 * Δ + 1) := by
  rw [shapovalovMatrix_apply, dp_two_ones, Verma.shapovalovPairing_ket_left,
    Verma.applyRevPos_cons, rev_single, Verma.LOp_pos_ket_cons K c Δ 1 Nat.one_pos]
  simp only [↓reduceIte, sub_self, show centralCoeff ((1 : ℕ) : ℤ) = 0 from centralCoeff_one,
    map_zero, zero_mul, zero_smul, add_zero, Verma.LOp_zero_ket, DescPart.weight_singleton]
  rw [L1_k1, map_smul, Verma.LOp_neg_vacuum K c Δ 1 Nat.one_pos]
  simp only [map_add, map_smul, ← Int.cast_smul_eq_zsmul K, smul_eq_mul,
    ← rev_single K c Δ 1 Nat.one_pos, ← Verma.shapovalovPairing_ket_left, p11]; push_cast; ring

/-- Level-`2` Kac--Shapovalov determinant in `2 × 2` minor form. -/
theorem det_shapovalovMatrix_two : (shapovalovMatrix K c Δ 2).det =
    (4 * Δ + algebraMap ℚ K (1 / 2) * c) * (4 * Δ * (2 * Δ + 1)) - (6 * Δ) ^ 2 := by
  rw [← Matrix.det_submatrix_equiv_self p2_equiv.symm, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, show p2_equiv.symm 0 = partitionTwoIndiscrete by rfl,
    show p2_equiv.symm 1 = partitionTwoOnes by rfl, shapovalovMatrix_two_indiscrete_indiscrete,
    shapovalovMatrix_two_ones_ones, shapovalovMatrix_two_indiscrete_ones,
    shapovalovMatrix_two_ones_indiscrete]; ring

/-- Factored Kac determinant at level `2`:
`det G_2(c, Δ) = 2 * Δ * (16 * Δ^2 + 2 * (c - 5) * Δ + c)`. -/
theorem det_shapovalovMatrix_two_factored :
    (shapovalovMatrix K c Δ 2).det = 2 * Δ * (16 * Δ ^ 2 + 2 * (c - 5) * Δ + c) := by
  have hhalf : algebraMap ℚ K (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num
  rw [det_shapovalovMatrix_two, show (4 * Δ + algebraMap ℚ K (1 / 2) * c) *
    (4 * Δ * (2 * Δ + 1)) - (6 * Δ) ^ 2 = 2 * Δ * (16 * Δ ^ 2 - 10 * Δ) +
    (algebraMap ℚ K (1 / 2) * 2) * c * (4 * Δ ^ 2 + 2 * Δ) by ring, hhalf]; ring
end GramMatrix

/-! ### 4. 4-Point Virasoro Conformal Block Formal Power Series -/

section ConformalBlock
variable (K : Type*) [CommRing K]

private def dcList (Δ Δ₂ Δ₁ : K) : List ℕ → K
  | [] => 1
  | m :: ls => (Δ + (ls.sum : K) + (m : K) * Δ₂ - Δ₁) * dcList Δ Δ₂ Δ₁ ls

/-- Chiral 3-point primary-descendant coupling coefficient for `l : DescPart`. -/
def descendantCoupling (Δ Δ₂ Δ₁ : K) (l : DescPart) : K := dcList K Δ Δ₂ Δ₁ l.parts

@[simp, grind =] theorem descendantCoupling_empty (Δ Δ₂ Δ₁ : K) :
    descendantCoupling K Δ Δ₂ Δ₁ DescPart.empty = 1 := by rfl

@[simp, grind =] theorem descendantCoupling_cons (Δ Δ₂ Δ₁ : K) (m : ℕ) (hm : 0 < m)
    (ls : DescPart) (hls : ∀ a ∈ ls.parts, a ≤ m) :
    descendantCoupling K Δ Δ₂ Δ₁ (DescPart.cons m hm ls hls) =
      (Δ + (ls.weight : K) + (m : K) * Δ₂ - Δ₁) * descendantCoupling K Δ Δ₂ Δ₁ ls := by
  simp [descendantCoupling, dcList, DescPart.weight_def]

private lemma dcList_zero {Δ Δ₁ : K} (hΔ : Δ = Δ₁) : ∀ ls : List ℕ, ls ≠ [] →
    dcList K Δ 0 Δ₁ ls = 0
  | [], h => absurd rfl h
  | _ :: [], _ => by simp [dcList, hΔ]
  | _ :: a :: as, _ => by rw [dcList, dcList_zero hΔ (a :: as) (by simp), mul_zero]

/-- Vanishing of the descendant coupling whenever `Δ₂ = 0`, `Δ = Δ₁`, and `1 ≤ l.weight`. -/
theorem descendantCoupling_eq_zero_of_zero_right {Δ Δ₁ : K} (hΔ : Δ = Δ₁) {l : DescPart}
    (hl : 1 ≤ l.weight) : descendantCoupling K Δ 0 Δ₁ l = 0 :=
  dcList_zero K hΔ l.parts fun hnil ↦ by
    have : l.weight = 0 := by simp [DescPart.weight_def, hnil]
    omega

variable [Algebra ℚ K]
/-- Level-`N` coefficient of the 4-point Virasoro conformal block formal power series. -/
noncomputable def conformalBlockCoeff (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) (N : ℕ) : K :=
  ∑ p : Nat.Partition N, ∑ q : Nat.Partition N, descendantCoupling K Δ Δ₂ Δ₁
    ((descPartLevelEquiv N).symm p).1 * (shapovalovMatrix K c Δ N)⁻¹ p q *
    descendantCoupling K Δ Δ₃ Δ₄ ((descPartLevelEquiv N).symm q).1

theorem conformalBlockCoeff_def (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) (N : ℕ) :
    conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄ N = ∑ p : Nat.Partition N, ∑ q : Nat.Partition N,
      descendantCoupling K Δ Δ₂ Δ₁ ((descPartLevelEquiv N).symm p).1 *
        (shapovalovMatrix K c Δ N)⁻¹ p q *
        descendantCoupling K Δ Δ₃ Δ₄ ((descPartLevelEquiv N).symm q).1 := by rfl

/-- The 4-point Virasoro conformal block formal power series in `PowerSeries K`. -/
noncomputable def conformalBlockSeries (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) : PowerSeries K :=
  PowerSeries.mk (conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄)

theorem conformalBlockSeries_def (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) : conformalBlockSeries K c Δ Δ₁ Δ₂ Δ₃ Δ₄ =
    PowerSeries.mk (conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄) := by rfl

@[simp, grind =] theorem coeff_conformalBlockSeries (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) (N : ℕ) :
    PowerSeries.coeff N (conformalBlockSeries K c Δ Δ₁ Δ₂ Δ₃ Δ₄) =
      conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄ N := PowerSeries.coeff_mk N _

/-- The constant term of `conformalBlockSeries` equals the level-`0` coefficient. -/
theorem constantCoeff_conformalBlockSeries (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) :
    PowerSeries.constantCoeff (conformalBlockSeries K c Δ Δ₁ Δ₂ Δ₃ Δ₄) =
      conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_conformalBlockSeries]

@[simp, grind =] theorem conformalBlockCoeff_zero (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) :
    conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄ 0 = 1 := by
  rw [conformalBlockCoeff_def, shapovalovMatrix_zero_eq_one, inv_one]
  simp [Unique.eq_default, dp_zero]

/-- Level-`1` conformal block coefficient over a commutative `ℚ`-algebra if `2 * Δ` is unit. -/
theorem conformalBlockCoeff_one_of_isUnit (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) (hΔ : IsUnit (2 * Δ)) :
    conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄ 1 =
      (Δ + Δ₂ - Δ₁) * (Δ + Δ₃ - Δ₄) * (↑hΔ.unit⁻¹ : K) := by
  have hinv : (shapovalovMatrix K c Δ 1)⁻¹ = (↑hΔ.unit⁻¹ : K) • 1 := Matrix.inv_eq_right_inv (by
    rw [shapovalovMatrix_one_eq_smul, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      IsUnit.mul_val_inv, one_smul])
  have hc : ∀ (x y : K) (p : Nat.Partition 1),
      descendantCoupling K Δ x y ((descPartLevelEquiv 1).symm p).1 = Δ + x - y := fun x y p ↦ by
    rw [dp_single Nat.one_pos p (Nat.Partition.partition_one_parts p), DescPart.singleton_def,
      descendantCoupling_cons, descendantCoupling_empty, DescPart.weight_empty]; simp
  rw [conformalBlockCoeff_def, hinv]; simp only [Finset.univ_unique, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hc]; ring

/-- Level-`1` conformal block coefficient over a field:
`F_1 = (Δ + Δ₂ - Δ₁) * (Δ + Δ₃ - Δ₄) / (2 * Δ)`. -/
theorem conformalBlockCoeff_one {F : Type*} [Field F] [Algebra ℚ F]
    (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : F) (hΔ : 2 * Δ ≠ 0) :
    conformalBlockCoeff F c Δ Δ₁ Δ₂ Δ₃ Δ₄ 1 = (Δ + Δ₂ - Δ₁) * (Δ + Δ₃ - Δ₄) / (2 * Δ) := by
  have hu := isUnit_iff_ne_zero.mpr hΔ
  have hinv : (↑hu.unit⁻¹ : F) = (2 * Δ)⁻¹ :=
    mul_left_cancel₀ hΔ (by rw [IsUnit.mul_val_inv, mul_inv_cancel₀ hΔ])
  rw [conformalBlockCoeff_one_of_isUnit F c Δ Δ₁ Δ₂ Δ₃ Δ₄ hu, hinv, div_eq_mul_inv]

/-- Symmetry of the 4-point Virasoro conformal block under `(Δ₁, Δ₂) ↔ (Δ₄, Δ₃)`. -/
theorem conformalBlockSeries_swap_pair (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) :
    conformalBlockSeries K c Δ Δ₁ Δ₂ Δ₃ Δ₄ = conformalBlockSeries K c Δ Δ₄ Δ₃ Δ₂ Δ₁ := by
  ext N; simp only [coeff_conformalBlockSeries, conformalBlockCoeff_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [((shapovalovMatrix_isSymm K c Δ N).inv).apply q p]; ring

/-- Degeneration when `Δ₂ = 0` and `Δ = Δ₁`: all coefficients of degree `N ≥ 1` vanish. -/
theorem conformalBlockCoeff_eq_zero_of_zero_right (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) (hΔ₂ : Δ₂ = 0)
    (hΔ : Δ = Δ₁) {N : ℕ} (hN : 1 ≤ N) : conformalBlockCoeff K c Δ Δ₁ Δ₂ Δ₃ Δ₄ N = 0 := by
  subst hΔ₂; rw [conformalBlockCoeff_def]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hw : 1 ≤ ((descPartLevelEquiv N).symm p).1.weight := by
    rw [((descPartLevelEquiv N).symm p).2]; exact hN
  rw [descendantCoupling_eq_zero_of_zero_right K hΔ hw, zero_mul, zero_mul]

/-- When `Δ₂ = 0` and `Δ = Δ₁`, the 4-point Virasoro conformal block collapses to `1`. -/
theorem conformalBlockSeries_eq_one_of_zero_right (c Δ Δ₁ Δ₂ Δ₃ Δ₄ : K) (hΔ₂ : Δ₂ = 0)
    (hΔ : Δ = Δ₁) : conformalBlockSeries K c Δ Δ₁ Δ₂ Δ₃ Δ₄ = 1 := by
  ext N; rcases N with _ | N
  · simp [conformalBlockCoeff_zero]
  · simp [conformalBlockCoeff_eq_zero_of_zero_right K c Δ Δ₁ Δ₂ Δ₃ Δ₄ hΔ₂ hΔ (Nat.succ_pos N)]

end ConformalBlock
end Virasoro
end LieAlgebra
