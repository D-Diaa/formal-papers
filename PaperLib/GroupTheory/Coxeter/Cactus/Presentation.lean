module

public import PaperLib.GroupTheory.Coxeter.Cactus.Basic

/-!
# Berenstein--Kirillov Adjacent-Generator Presentation of Cactus Groups

Formalization of the Berenstein--Kirillov adjacent-generator presentation $J_n^{\mathrm{adj}}$
(`PaperLib.CactusGroup.AdjGroup n`) of the finite-degree cactus group due to Chmutov, Glick, and
Pylyavskyy (*The Berenstein--Kirillov group and cactus groups*, J. Comb. Algebra **4** (2020),
Theorem 1.8), constructing canonical group isomorphisms `PaperLib.CactusOneIndexedGroup.equivAdj`
($J_n^{(1)} \simeq J_n^{\mathrm{adj}}$) and `PaperLib.CactusGroup.equivAdj`
($J_n \simeq J_n^{\mathrm{adj}}$) for every $n \in \mathbb{N}$.

Given elements $t_1, \dots, t_{n-1}$ in a monoid or group, we evaluate descending products
`PaperLib.CactusGroup.bkDescProd`, promotion words `PaperLib.CactusGroup.bkPromWord`
($\partial_k = t_{k-1} \cdots t_1$), ascending products `PaperLib.CactusGroup.bkAscProd`, evacuation
words `PaperLib.CactusGroup.bkEvacWord` ($q_m = \partial_1 \cdots \partial_{m+1}$), and interval
reversal words `PaperLib.CactusGroup.bkIntervalWord` ($q_{j,k} = q_{k-1} q_{k-j} q_{k-1}$). Purely
from the right-angled Coxeter relations $t_i^2 = 1$ and $t_i t_j = t_j t_i$ ($|i - j| > 1$), we
prove that every $q_m$ and $q_{j,k}$ is an involution and that nested interval reversal words
satisfy $q_{a,b} q_{c,d} q_{a,b} = q_{a+b-d, a+b-c}$ for $1 \le a \le c < d \le b \le n$.
Adjoining $(t_i q_{j,k})^2 = 1$ for $i + 1 < j < k \le n$ yields disjoint interval commutation and
the universal lifts `PaperLib.CactusOneIndexedGroup.liftOfAdjacent` and
`PaperLib.CactusGroup.liftOfAdjacent`, inverted on `PaperLib.CactusGroup.AdjGroup n` via
$t_i \mapsto s_{[1,i]} s_{[1,i+1]} s_{[1,i]} s_{[1,i-1]}$ (with $s_{[1,1]} = 1$).

## Main definitions

- `PaperLib.CactusGroup.bkDescProd`, `PaperLib.CactusGroup.bkPromWord`,
  `PaperLib.CactusGroup.bkAscProd`, `PaperLib.CactusGroup.bkEvacWord`,
  `PaperLib.CactusGroup.bkIntervalWord`, `PaperLib.CactusGroup.extendFinAdjSeq`:
  polymorphic Berenstein--Kirillov promotion, evacuation, and interval reversal words.
- `PaperLib.CactusOneIndexedGroup.liftOfAdjacent`, `PaperLib.CactusGroup.liftOfAdjacent`:
  universal cactus homomorphisms from adjacent switch families.
- `PaperLib.CactusGroup.AdjRel`, `PaperLib.CactusGroup.adjRelSet`, `PaperLib.CactusGroup.AdjGroup`,
  `PaperLib.CactusGroup.AdjGroup.gen`, `PaperLib.CactusGroup.AdjGroup.t`,
  `PaperLib.CactusGroup.AdjGroup.lift`, `PaperLib.CactusGroup.AdjGroup.liftSeq`: the
  Chmutov--Glick--Pylyavskyy presented group $J_n^{\mathrm{adj}}$ on $n - 1$ generators.
- `PaperLib.CactusOneIndexedGroup.prefixGen`, `PaperLib.CactusOneIndexedGroup.adjSwitch`,
  `PaperLib.CactusOneIndexedGroup.toAdj`, `PaperLib.CactusGroup.AdjGroup.toOneIndexed`,
  `PaperLib.CactusOneIndexedGroup.equivAdj`, `PaperLib.CactusGroup.equivAdj`,
  `PaperLib.CactusGroup.AdjGroup.twoMulEquiv`: explicit inverse homomorphisms and group
  isomorphisms $J_n^{(1)} \simeq J_n^{\mathrm{adj}}$, $J_n \simeq J_n^{\mathrm{adj}}$, and
  $J_2^{\mathrm{adj}} \simeq \mathbb{Z}/2\mathbb{Z}$.

## Main results

- `PaperLib.MonoidHom.map_bkPromWord`, `PaperLib.MonoidHom.map_bkEvacWord`,
  `PaperLib.MonoidHom.map_bkIntervalWord`: monoid-homomorphism naturality of Berenstein--Kirillov
  words.
- `PaperLib.CactusGroup.bkEvacWord_eq_bkAscProd_mul`, `PaperLib.CactusGroup.bkEvacWord_mul_self`,
  `PaperLib.CactusGroup.bkIntervalWord_mul_self`, `PaperLib.CactusGroup.bkEvacWord_recover_t`,
  `PaperLib.CactusGroup.bkAscProd_conj_bkIntervalWord`,
  `PaperLib.CactusGroup.bkEvacWord_conj_bkIntervalWord`, `PaperLib.CactusGroup.bkIntervalWord_conj`
  (and universal `ℕ`-indexed `_of_forall` counterparts): right-angled Coxeter involution,
  recovery, shift, and subinterval conjugation identities.
- `PaperLib.CactusGroup.comm_bkIntervalWord_of_sq_eq_one`,
  `PaperLib.CactusGroup.bkIntervalWord_comm_of_lt`: disjoint commutation identities from
  $(t_i q_{j,k})^2 = 1$.
- `PaperLib.CactusOneIndexedGroup.equivAdj_gen`, `PaperLib.CactusOneIndexedGroup.equivAdj_symm_gen`,
  `PaperLib.CactusGroup.equivAdj_gen`, `PaperLib.CactusGroup.equivAdj_symm_gen`: generator-level
  formulas for the canonical equivalences.
- `PaperLib.CactusGroup.AdjGroup.subsingleton_of_le_one`,
  `PaperLib.CactusGroup.AdjGroup.instSubsingletonOne`,
  `PaperLib.CactusGroup.AdjGroup.nontrivial_of_two_le`, `PaperLib.CactusGroup.AdjGroup.card_two`,
  `PaperLib.CactusGroup.AdjGroup.not_isMulCommutative_of_three_le`,
  `PaperLib.CactusGroup.AdjGroup.not_isMulCommutative_three`: low-degree structural witnesses for
  $J_n^{\mathrm{adj}}$.

## References

- M. Chmutov, M. Glick, and P. Pylyavskyy, *The Berenstein--Kirillov group and cactus groups*,
  J. Comb. Algebra **4** (2020), Theorem 1.8.
- A. Henriques and J. Kamnitzer, *Crystals and coboundary categories*, Duke Math. J. **132**
  (2006), 191–216, `doi:10.1215/s0012-7094-06-13221-0`.
- M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Springer, 2025 (orig. 2008),
  `doi:10.1007/978-3-031-91303-7`.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, GTM **231**, Springer, 2005,
  `doi:10.1007/3-540-27596-7`, ISBN `978-3-540-44238-7`.
-/

public section

namespace PaperLib

/-! ### Polymorphic Berenstein--Kirillov words in a monoid -/

namespace CactusGroup

section MonoidWords
variable {M : Type*} [Monoid M]

/-- Descending product $d_m(t) = t_m t_{m-1} \cdots t_1$ in a monoid, with $d_0(t) = 1$ and
$d_{m+1}(t) = t_{m+1} d_m(t)$. -/
@[expose] def bkDescProd (t : ℕ → M) : ℕ → M
  | 0 => 1
  | m + 1 => t (m + 1) * bkDescProd t m

@[simp, grind =] lemma bkDescProd_zero (t : ℕ → M) : bkDescProd t 0 = 1 := rfl

@[simp, grind =] lemma bkDescProd_succ (t : ℕ → M) (m : ℕ) :
    bkDescProd t (m + 1) = t (m + 1) * bkDescProd t m := rfl

lemma bkDescProd_def (t : ℕ → M) (m : ℕ) :
    bkDescProd t m = match m with | 0 => 1 | r + 1 => t (r + 1) * bkDescProd t r := by
  cases m <;> rfl

lemma bkDescProd_one (t : ℕ → M) : bkDescProd t 1 = t 1 := mul_one (t 1)

/-- Berenstein--Kirillov promotion word $\partial_k(t) = t_{k-1} t_{k-2} \cdots t_1 = d_{k-1}(t)$,
satisfying $\partial_0 = \partial_1 = 1$, $\partial_2 = t_1$, and
$\partial_{m+2} = t_{m+1} \partial_{m+1}$. -/
@[expose] def bkPromWord (t : ℕ → M) (k : ℕ) : M := bkDescProd t (k - 1)

lemma bkPromWord_def (t : ℕ → M) (k : ℕ) : bkPromWord t k = bkDescProd t (k - 1) := rfl

@[simp, grind =] lemma bkPromWord_zero (t : ℕ → M) : bkPromWord t 0 = 1 := rfl

@[simp, grind =] lemma bkPromWord_one (t : ℕ → M) : bkPromWord t 1 = 1 := rfl

@[simp, grind =] lemma bkPromWord_succ_succ (t : ℕ → M) (m : ℕ) :
    bkPromWord t (m + 2) = t (m + 1) * bkPromWord t (m + 1) := rfl

lemma bkPromWord_two (t : ℕ → M) : bkPromWord t 2 = t 1 := mul_one (t 1)

/-- Ascending product $a_m(t) = t_1 t_2 \cdots t_m$ in a monoid, with $a_0(t) = 1$ and
$a_{m+1}(t) = a_m(t) t_{m+1}$. -/
@[expose] def bkAscProd (t : ℕ → M) : ℕ → M
  | 0 => 1
  | m + 1 => bkAscProd t m * t (m + 1)

@[simp, grind =] lemma bkAscProd_zero (t : ℕ → M) : bkAscProd t 0 = 1 := rfl

@[simp, grind =] lemma bkAscProd_succ (t : ℕ → M) (m : ℕ) :
    bkAscProd t (m + 1) = bkAscProd t m * t (m + 1) := rfl

lemma bkAscProd_def (t : ℕ → M) (m : ℕ) :
    bkAscProd t m = match m with | 0 => 1 | r + 1 => bkAscProd t r * t (r + 1) := by
  cases m <;> rfl

lemma bkAscProd_one (t : ℕ → M) : bkAscProd t 1 = t 1 := one_mul (t 1)

/-- Berenstein--Kirillov evacuation word $q_m(t) = t_1 (t_2 t_1) \cdots (t_m \cdots t_1) =
\partial_1 \partial_2 \cdots \partial_{m+1}$, with $q_0(t) = 1$ and
$q_{m+1}(t) = q_m(t) d_{m+1}(t)$. -/
@[expose] def bkEvacWord (t : ℕ → M) : ℕ → M
  | 0 => 1
  | m + 1 => bkEvacWord t m * bkDescProd t (m + 1)

@[simp, grind =] lemma bkEvacWord_zero (t : ℕ → M) : bkEvacWord t 0 = 1 := rfl

@[simp, grind =] lemma bkEvacWord_succ (t : ℕ → M) (m : ℕ) :
    bkEvacWord t (m + 1) = bkEvacWord t m * bkDescProd t (m + 1) := rfl

lemma bkEvacWord_def (t : ℕ → M) (m : ℕ) :
    bkEvacWord t m = match m with | 0 => 1 | r + 1 => bkEvacWord t r * bkDescProd t (r + 1) := by
  cases m <;> rfl

lemma bkEvacWord_one (t : ℕ → M) : bkEvacWord t 1 = t 1 := by simp

lemma bkEvacWord_succ_eq_mul_bkPromWord (t : ℕ → M) (m : ℕ) :
    bkEvacWord t (m + 1) = bkEvacWord t m * bkPromWord t (m + 2) := rfl

/-- Factorization $q_m(t) = \partial_1(t) \partial_2(t) \cdots \partial_{m+1}(t)$ of the evacuation
word into promotion words. -/
theorem prod_map_bkPromWord_eq_bkEvacWord (t : ℕ → M) (m : ℕ) :
    ((List.range (m + 1)).map (fun r ↦ bkPromWord t (r + 1))).prod = bkEvacWord t m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, bkEvacWord_succ_eq_mul_bkPromWord]

/-- Berenstein--Kirillov interval reversal word $q_{j,k}(t) = q_{k-1}(t) q_{k-j}(t) q_{k-1}(t)$
associated to a $1$-indexed interval $[j, k]$. -/
@[expose] def bkIntervalWord (t : ℕ → M) (j k : ℕ) : M :=
  bkEvacWord t (k - 1) * bkEvacWord t (k - j) * bkEvacWord t (k - 1)

lemma bkIntervalWord_def (t : ℕ → M) (j k : ℕ) :
    bkIntervalWord t j k = bkEvacWord t (k - 1) * bkEvacWord t (k - j) * bkEvacWord t (k - 1) :=
  rfl

@[simp, grind =] lemma bkIntervalWord_zero_right (t : ℕ → M) (j : ℕ) :
    bkIntervalWord t j 0 = 1 := by simp [bkIntervalWord_def]

lemma bkIntervalWord_one_two (t : ℕ → M) (ht : t 1 * t 1 = 1) :
    bkIntervalWord t 1 2 = t 1 := by simp [bkIntervalWord_def, ht]

/-- Congruence of `bkDescProd` when two sequences agree on `{1, ..., m}`. -/
lemma bkDescProd_congr {t₁ t₂ : ℕ → M} {m : ℕ} (h : ∀ i, 1 ≤ i → i ≤ m → t₁ i = t₂ i) :
    bkDescProd t₁ m = bkDescProd t₂ m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [bkDescProd_succ, bkDescProd_succ, h (r + 1) (by omega) le_rfl,
      ih (fun i h1 hr ↦ h i h1 (by omega))]

/-- Congruence of `bkPromWord` when two sequences agree on `{1, ..., k - 1}`. -/
lemma bkPromWord_congr {t₁ t₂ : ℕ → M} {k : ℕ} (h : ∀ i, 1 ≤ i → i < k → t₁ i = t₂ i) :
    bkPromWord t₁ k = bkPromWord t₂ k :=
  bkDescProd_congr (fun i h1 hi ↦ h i h1 (by omega))

/-- Congruence of `bkAscProd` when two sequences agree on `{1, ..., m}`. -/
lemma bkAscProd_congr {t₁ t₂ : ℕ → M} {m : ℕ} (h : ∀ i, 1 ≤ i → i ≤ m → t₁ i = t₂ i) :
    bkAscProd t₁ m = bkAscProd t₂ m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [bkAscProd_succ, bkAscProd_succ, ih (fun i h1 hr ↦ h i h1 (by omega)),
      h (r + 1) (by omega) le_rfl]

/-- Congruence of `bkEvacWord` when two sequences agree on `{1, ..., m}`. -/
lemma bkEvacWord_congr {t₁ t₂ : ℕ → M} {m : ℕ} (h : ∀ i, 1 ≤ i → i ≤ m → t₁ i = t₂ i) :
    bkEvacWord t₁ m = bkEvacWord t₂ m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [bkEvacWord_succ, bkEvacWord_succ, ih (fun i h1 hr ↦ h i h1 (by omega)),
      bkDescProd_congr h]

/-- Congruence of `bkIntervalWord` for `1 ≤ j` when two sequences agree on `{1, ..., k - 1}`. -/
lemma bkIntervalWord_congr {t₁ t₂ : ℕ → M} {j k : ℕ} (hj : 1 ≤ j)
    (h : ∀ i, 1 ≤ i → i < k → t₁ i = t₂ i) :
    bkIntervalWord t₁ j k = bkIntervalWord t₂ j k := by
  rw [bkIntervalWord_def, bkIntervalWord_def,
    bkEvacWord_congr (m := k - 1) (fun i h1 hi ↦ h i h1 (by omega)),
    bkEvacWord_congr (m := k - j) (fun i h1 hi ↦ h i h1 (by omega))]

/-- Any element commuting with `t 1, ..., t m` commutes with `bkDescProd t m`. -/
lemma commute_bkDescProd_of_forall {t : ℕ → M} {g : M} {m : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ m → g * t i = t i * g) :
    g * bkDescProd t m = bkDescProd t m * g := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [bkDescProd_succ, ← mul_assoc, h (r + 1) (by omega) le_rfl, mul_assoc,
      ih (fun i h1 hr ↦ h i h1 (by omega)), ← mul_assoc]

/-- Any element commuting with `t 1, ..., t m` commutes with `bkAscProd t m`. -/
lemma commute_bkAscProd_of_forall {t : ℕ → M} {g : M} {m : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ m → g * t i = t i * g) :
    g * bkAscProd t m = bkAscProd t m * g := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [bkAscProd_succ, ← mul_assoc, ih (fun i h1 hr ↦ h i h1 (by omega)), mul_assoc,
      h (r + 1) (by omega) le_rfl, ← mul_assoc]

/-- Any element commuting with `t 1, ..., t m` commutes with `bkEvacWord t m`. -/
lemma commute_bkEvacWord_of_forall {t : ℕ → M} {g : M} {m : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ m → g * t i = t i * g) :
    g * bkEvacWord t m = bkEvacWord t m * g := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [bkEvacWord_succ, ← mul_assoc, ih (fun i h1 hr ↦ h i h1 (by omega)), mul_assoc,
      commute_bkDescProd_of_forall h, ← mul_assoc]

/-- Any element commuting with `t 1, ..., t (k - 1)` commutes with `bkIntervalWord t j k`
for `1 ≤ j`. -/
lemma commute_bkIntervalWord_of_forall {t : ℕ → M} {g : M} {j k : ℕ} (hj : 1 ≤ j)
    (h : ∀ i, 1 ≤ i → i < k → g * t i = t i * g) :
    g * bkIntervalWord t j k = bkIntervalWord t j k * g := by
  have hc1 : g * bkEvacWord t (k - 1) = bkEvacWord t (k - 1) * g :=
    commute_bkEvacWord_of_forall (fun i h1 hi ↦ h i h1 (by omega))
  have hc2 : g * bkEvacWord t (k - j) = bkEvacWord t (k - j) * g :=
    commute_bkEvacWord_of_forall (fun i h1 hi ↦ h i h1 (by omega))
  calc g * bkIntervalWord t j k
      = (g * bkEvacWord t (k - 1)) * (bkEvacWord t (k - j) * bkEvacWord t (k - 1)) := by
          simp only [bkIntervalWord_def, mul_assoc]
    _ = bkEvacWord t (k - 1) * ((g * bkEvacWord t (k - j)) * bkEvacWord t (k - 1)) := by
          rw [hc1]; simp only [mul_assoc]
    _ = bkEvacWord t (k - 1) * (bkEvacWord t (k - j) * (g * bkEvacWord t (k - 1))) := by
          rw [hc2]; simp only [mul_assoc]
    _ = bkIntervalWord t j k * g := by rw [hc1]; simp only [bkIntervalWord_def, mul_assoc]

end MonoidWords

section ExtendFinSeq

/-- Extend a finite family `f : Fin (n - 1) → M` to a `1`-indexed sequence `ℕ → M` sending
`i` (`1 ≤ i < n`) to `f ⟨i - 1, _⟩` and indices outside `[1, n - 1]` to `1`. -/
@[expose] def extendFinAdjSeq {M : Type*} [One M] {n : ℕ} (f : Fin (n - 1) → M) (i : ℕ) : M :=
  if h : 1 ≤ i ∧ i < n then f ⟨i - 1, by omega⟩ else 1

lemma extendFinAdjSeq_def {M : Type*} [One M] {n : ℕ} (f : Fin (n - 1) → M) (i : ℕ) :
    extendFinAdjSeq f i = if h : 1 ≤ i ∧ i < n then f ⟨i - 1, by omega⟩ else 1 := rfl

lemma extendFinAdjSeq_of_bounds {M : Type*} [One M] {n : ℕ} (f : Fin (n - 1) → M) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i < n) : extendFinAdjSeq f i = f ⟨i - 1, by omega⟩ :=
  dite_eq_left ⟨h1, hn⟩

@[simp, grind =] lemma extendFinAdjSeq_succ_val {M : Type*} [One M] {n : ℕ}
    (f : Fin (n - 1) → M) (i : Fin (n - 1)) : extendFinAdjSeq f (i.val + 1) = f i :=
  extendFinAdjSeq_of_bounds f (by omega) (by have := i.isLt; omega)

@[simp, grind =] lemma extendFinAdjSeq_zero {M : Type*} [One M] {n : ℕ} (f : Fin (n - 1) → M) :
    extendFinAdjSeq f 0 = 1 := dite_eq_right (by omega)

lemma extendFinAdjSeq_of_le {M : Type*} [One M] {n : ℕ} (f : Fin (n - 1) → M) {i : ℕ}
    (hi : n ≤ i) : extendFinAdjSeq f i = 1 := dite_eq_right (by omega)

end ExtendFinSeq
end CactusGroup

section MonoidHomMaps
variable {M N : Type*} [Monoid M] [Monoid N]

/-- Monoid homomorphisms commute with `CactusGroup.bkDescProd`. -/
@[simp, grind =] theorem MonoidHom.map_bkDescProd (φ : M →* N) (t : ℕ → M) (m : ℕ) :
    φ (CactusGroup.bkDescProd t m) = CactusGroup.bkDescProd (fun i ↦ φ (t i)) m := by
  induction m with
  | zero => exact map_one φ
  | succ r ih => simp [ih]

/-- Monoid homomorphisms commute with `CactusGroup.bkPromWord`. -/
@[simp, grind =] theorem MonoidHom.map_bkPromWord (φ : M →* N) (t : ℕ → M) (k : ℕ) :
    φ (CactusGroup.bkPromWord t k) = CactusGroup.bkPromWord (fun i ↦ φ (t i)) k :=
  MonoidHom.map_bkDescProd φ t (k - 1)

/-- Monoid homomorphisms commute with `CactusGroup.bkAscProd`. -/
@[simp, grind =] theorem MonoidHom.map_bkAscProd (φ : M →* N) (t : ℕ → M) (m : ℕ) :
    φ (CactusGroup.bkAscProd t m) = CactusGroup.bkAscProd (fun i ↦ φ (t i)) m := by
  induction m with
  | zero => exact map_one φ
  | succ r ih => simp [ih]

/-- Monoid homomorphisms commute with `CactusGroup.bkEvacWord`. -/
@[simp, grind =] theorem MonoidHom.map_bkEvacWord (φ : M →* N) (t : ℕ → M) (m : ℕ) :
    φ (CactusGroup.bkEvacWord t m) = CactusGroup.bkEvacWord (fun i ↦ φ (t i)) m := by
  induction m with
  | zero => exact map_one φ
  | succ r ih => simp [ih]

/-- Monoid homomorphisms commute with `CactusGroup.bkIntervalWord`. -/
@[simp, grind =] theorem MonoidHom.map_bkIntervalWord (φ : M →* N) (t : ℕ → M) (j k : ℕ) :
    φ (CactusGroup.bkIntervalWord t j k) = CactusGroup.bkIntervalWord (fun i ↦ φ (t i)) j k := by
  simp [CactusGroup.bkIntervalWord_def]

@[simp, grind =] lemma MonoidHom.map_extendFinAdjSeq (φ : M →* N) {n : ℕ}
    (f : Fin (n - 1) → M) (i : ℕ) :
    φ (CactusGroup.extendFinAdjSeq f i) = CactusGroup.extendFinAdjSeq (fun k ↦ φ (f k)) i := by
  rw [CactusGroup.extendFinAdjSeq_def, CactusGroup.extendFinAdjSeq_def]
  split_ifs with h
  · rfl
  · exact map_one φ

end MonoidHomMaps

/-! ### Right-angled Coxeter identities for promotion, evacuation, and interval words -/

namespace CactusGroup

section RightAngledIdentities
variable {M : Type*} [Monoid M]

private lemma bkDescProd_mul_bkAscProd {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1) {m : ℕ} (hm : m < n) :
    bkDescProd t m * bkAscProd t m = 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    calc bkDescProd t (r + 1) * bkAscProd t (r + 1)
        = t (r + 1) * (bkDescProd t r * bkAscProd t r) * t (r + 1) := by
            simp only [bkDescProd_succ, bkAscProd_succ, mul_assoc]
      _ = t (r + 1) * t (r + 1) := by rw [ih (by omega), mul_one]
      _ = 1 := h_inv (r + 1) (by omega) hm

/-- Under non-adjacent commutativity $t_i t_j = t_j t_i$ for $1 \le i$ and $i + 1 < j < n$,
the evacuation word satisfies $q_m(t) = a_m(t) q_{m-1}(t)$ for every $1 \le m < n$. -/
theorem bkEvacWord_eq_bkAscProd_mul {n : ℕ} {t : ℕ → M}
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    bkEvacWord t m = bkAscProd t m * bkEvacWord t (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  clear hm1
  induction r with
  | zero => simp
  | succ k ih =>
    have hk_eq : bkEvacWord t (k + 1) = bkAscProd t (k + 1) * bkEvacWord t k := ih (by omega)
    have hcomm_evac : bkEvacWord t k * t (k + 2) = t (k + 2) * bkEvacWord t k :=
      (commute_bkEvacWord_of_forall (t := t) (g := t (k + 2)) (m := k)
        (fun i h1 hik ↦ (h_comm i (k + 2) h1 (by omega) hmn).symm)).symm
    calc bkEvacWord t (k + 2)
        = bkEvacWord t (k + 1) * (t (k + 2) * bkDescProd t (k + 1)) := rfl
      _ = bkAscProd t (k + 1) * (bkEvacWord t k * t (k + 2)) * bkDescProd t (k + 1) := by
            rw [hk_eq]; simp only [mul_assoc]
      _ = (bkAscProd t (k + 1) * t (k + 2)) * (bkEvacWord t k * bkDescProd t (k + 1)) := by
            rw [hcomm_evac]; simp only [mul_assoc]
      _ = bkAscProd t (k + 2) * bkEvacWord t (k + 1) := rfl

/-- In any monoid where $t_i^2 = 1$ ($1 \le i < n$) and $t_i t_j = t_j t_i$ ($i + 1 < j < n$),
every evacuation word $q_m(t)$ with $m < n$ is an involution ($q_m(t)^2 = 1$). -/
theorem bkEvacWord_mul_self {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {m : ℕ} (hmn : m < n) :
    bkEvacWord t m * bkEvacWord t m = 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    have heq := bkEvacWord_eq_bkAscProd_mul h_comm (m := r + 1) (by omega) hmn
    calc bkEvacWord t (r + 1) * bkEvacWord t (r + 1)
        = (bkEvacWord t r * bkDescProd t (r + 1)) * bkEvacWord t (r + 1) := rfl
      _ = (bkEvacWord t r * bkDescProd t (r + 1)) * (bkAscProd t (r + 1) * bkEvacWord t r) := by
            rw [heq]; rfl
      _ = bkEvacWord t r * (bkDescProd t (r + 1) * bkAscProd t (r + 1)) * bkEvacWord t r := by
            simp only [mul_assoc]
      _ = bkEvacWord t r * bkEvacWord t r := by rw [bkDescProd_mul_bkAscProd h_inv hmn, mul_one]
      _ = 1 := ih (by omega)

/-- Every interval reversal word $q_{j,k}(t)$ with $1 \le j < k \le n$ is an involution under
the right-angled Coxeter relations. -/
theorem bkIntervalWord_mul_self {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkn : k ≤ n) :
    bkIntervalWord t j k * bkIntervalWord t j k = 1 := by
  have h1 : bkEvacWord t (k - 1) * bkEvacWord t (k - 1) = 1 :=
    bkEvacWord_mul_self h_inv h_comm (by omega)
  have h2 : bkEvacWord t (k - j) * bkEvacWord t (k - j) = 1 :=
    bkEvacWord_mul_self h_inv h_comm (by omega)
  calc bkIntervalWord t j k * bkIntervalWord t j k
      = bkEvacWord t (k - 1) * bkEvacWord t (k - j) *
          (bkEvacWord t (k - 1) * bkEvacWord t (k - 1)) *
          bkEvacWord t (k - j) * bkEvacWord t (k - 1) := by
          simp only [bkIntervalWord_def, mul_assoc]
    _ = bkEvacWord t (k - 1) * (bkEvacWord t (k - j) * bkEvacWord t (k - j)) *
          bkEvacWord t (k - 1) := by rw [h1, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [h2, mul_one, h1]

/-- Recovery identity $q_{i-1}(t) q_i(t) q_{i-1}(t) q_{i-2}(t) = t_i$ for $1 \le i < n$ (with
truncated subtraction $1 - 2 = 0$, $q_0 = 1$) under the right-angled Coxeter relations. -/
theorem bkEvacWord_recover_t {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    bkEvacWord t (i - 1) * bkEvacWord t i * bkEvacWord t (i - 1) * bkEvacWord t (i - 2) = t i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  rcases r with _ | m
  · simp
  · have hq1 : bkEvacWord t (m + 1) * bkEvacWord t (m + 1) = 1 :=
      bkEvacWord_mul_self h_inv h_comm (by omega)
    have hq0 : bkEvacWord t m * bkEvacWord t m = 1 :=
      bkEvacWord_mul_self h_inv h_comm (by omega)
    have hd : bkDescProd t (m + 1) = bkEvacWord t m * bkEvacWord t (m + 1) := by
      calc bkDescProd t (m + 1)
          = (bkEvacWord t m * bkEvacWord t m) * bkDescProd t (m + 1) := by rw [hq0, one_mul]
        _ = bkEvacWord t m * bkEvacWord t (m + 1) := by rw [mul_assoc, ← bkEvacWord_succ]
    have hqi : bkEvacWord t (m + 2) =
        bkEvacWord t (m + 1) * (t (m + 2) * (bkEvacWord t m * bkEvacWord t (m + 1))) := by
      rw [bkEvacWord_succ, bkDescProd_succ, hd]
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2, hqi]
    calc bkEvacWord t (m + 1) *
            (bkEvacWord t (m + 1) * (t (m + 2) * (bkEvacWord t m * bkEvacWord t (m + 1)))) *
            bkEvacWord t (m + 1) * bkEvacWord t m
        = (bkEvacWord t (m + 1) * bkEvacWord t (m + 1)) * t (m + 2) * bkEvacWord t m *
            (bkEvacWord t (m + 1) * bkEvacWord t (m + 1)) * bkEvacWord t m := by
            simp only [mul_assoc]
      _ = t (m + 2) * (bkEvacWord t m * bkEvacWord t m) := by
            rw [hq1, one_mul, mul_one]; simp only [mul_assoc]
      _ = t (m + 2) := by rw [hq0, mul_one]

/-- Shift conjugation identity $a_b(t) q_{u,v}(t) d_b(t) = q_{u+1, v+1}(t)$ for
$1 \le u < v \le b < n$ under the right-angled Coxeter relations. -/
theorem bkAscProd_conj_bkIntervalWord {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {u v b : ℕ} (hu : 1 ≤ u) (huv : u < v) (hvb : v ≤ b) (hbn : b < n) :
    bkAscProd t b * bkIntervalWord t u v * bkDescProd t b = bkIntervalWord t (u + 1) (v + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hvb
  clear hvb
  induction k with
  | zero =>
    rw [Nat.add_zero] at hbn ⊢
    have hqv1 : bkEvacWord t (v - 1) * bkEvacWord t (v - 1) = 1 :=
      bkEvacWord_mul_self h_inv h_comm (by omega)
    have ha : bkAscProd t v = bkEvacWord t v * bkEvacWord t (v - 1) := by
      calc bkAscProd t v
          = bkAscProd t v * (bkEvacWord t (v - 1) * bkEvacWord t (v - 1)) := by rw [hqv1, mul_one]
        _ = (bkAscProd t v * bkEvacWord t (v - 1)) * bkEvacWord t (v - 1) := by rw [mul_assoc]
        _ = bkEvacWord t v * bkEvacWord t (v - 1) := by
            rw [← bkEvacWord_eq_bkAscProd_mul h_comm (by omega) hbn]
    have hd : bkDescProd t v = bkEvacWord t (v - 1) * bkEvacWord t v := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ v by omega)
      subst hr
      calc bkDescProd t (r + 1)
          = (bkEvacWord t r * bkEvacWord t r) * bkDescProd t (r + 1) := by
              rw [bkEvacWord_mul_self h_inv h_comm (by omega), one_mul]
        _ = bkEvacWord t r * bkEvacWord t (r + 1) := by rw [mul_assoc, ← bkEvacWord_succ]
    have hsub : v + 1 - (u + 1) = v - u := by omega
    calc bkAscProd t v * bkIntervalWord t u v * bkDescProd t v
        = bkEvacWord t v * (bkEvacWord t (v - 1) * bkEvacWord t (v - 1)) * bkEvacWord t (v - u) *
            (bkEvacWord t (v - 1) * bkEvacWord t (v - 1)) * bkEvacWord t v := by
            rw [ha, hd, bkIntervalWord_def]; simp only [mul_assoc]
      _ = bkEvacWord t v * bkEvacWord t (v - u) * bkEvacWord t v := by rw [hqv1, mul_one, mul_one]
      _ = bkIntervalWord t (u + 1) (v + 1) := by rw [bkIntervalWord_def, Nat.add_sub_cancel, hsub]
  | succ r ih =>
    have hc : t (v + r + 1) * bkIntervalWord t u v = bkIntervalWord t u v * t (v + r + 1) :=
      commute_bkIntervalWord_of_forall hu (fun i h1 hiv ↦
        (h_comm i (v + r + 1) h1 (by omega) hbn).symm)
    have ht2 : t (v + r + 1) * t (v + r + 1) = 1 := h_inv (v + r + 1) (by omega) hbn
    calc bkAscProd t (v + (r + 1)) * bkIntervalWord t u v * bkDescProd t (v + (r + 1))
        = bkAscProd t (v + r) * (t (v + r + 1) * bkIntervalWord t u v) *
            t (v + r + 1) * bkDescProd t (v + r) := by
            rw [← Nat.add_assoc, bkAscProd_succ, bkDescProd_succ]; simp only [mul_assoc]
      _ = bkAscProd t (v + r) * bkIntervalWord t u v *
            (t (v + r + 1) * t (v + r + 1)) * bkDescProd t (v + r) := by
            rw [hc]; simp only [mul_assoc]
      _ = bkAscProd t (v + r) * bkIntervalWord t u v * bkDescProd t (v + r) := by rw [ht2, mul_one]
      _ = bkIntervalWord t (u + 1) (v + 1) := ih (by omega)

/-- Evacuation conjugation identity $q_{b-1}(t) q_{c,d}(t) q_{b-1}(t) = q_{1+b-d, 1+b-c}(t)$
for $1 \le c < d \le b \le n$ under the right-angled Coxeter relations. -/
theorem bkEvacWord_conj_bkIntervalWord {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {c d b : ℕ} (hc : 1 ≤ c) (hcd : c < d) (hdb : d ≤ b) (hbn : b ≤ n) :
    bkEvacWord t (b - 1) * bkIntervalWord t c d * bkEvacWord t (b - 1) =
      bkIntervalWord t (1 + b - d) (1 + b - c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdb
  clear hdb
  induction k with
  | zero =>
    rw [Nat.add_zero] at hbn ⊢
    have hqd : bkEvacWord t (d - 1) * bkEvacWord t (d - 1) = 1 :=
      bkEvacWord_mul_self h_inv h_comm (by omega)
    have hqdc : bkEvacWord t (d - c) * bkEvacWord t (d - c) = 1 :=
      bkEvacWord_mul_self h_inv h_comm (by omega)
    have hsub1 : 1 + d - d = 1 := by omega
    have hsub2 : 1 + d - c - 1 = d - c := by omega
    calc bkEvacWord t (d - 1) * bkIntervalWord t c d * bkEvacWord t (d - 1)
        = (bkEvacWord t (d - 1) * bkEvacWord t (d - 1)) * bkEvacWord t (d - c) *
            (bkEvacWord t (d - 1) * bkEvacWord t (d - 1)) := by
            simp only [bkIntervalWord_def, mul_assoc]
      _ = bkEvacWord t (d - c) := by rw [hqd, one_mul, mul_one]
      _ = bkEvacWord t (d - c) * bkEvacWord t (d - c) * bkEvacWord t (d - c) := by
            rw [hqdc, one_mul]
      _ = bkIntervalWord t (1 + d - d) (1 + d - c) := by rw [hsub1, bkIntervalWord_def, hsub2]
  | succ r ih =>
    have h_left : bkEvacWord t (d + r) = bkAscProd t (d + r) * bkEvacWord t (d + r - 1) :=
      bkEvacWord_eq_bkAscProd_mul h_comm (by omega) (by omega)
    have h_right : bkEvacWord t (d + r) = bkEvacWord t (d + r - 1) * bkDescProd t (d + r) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d + r by omega)
      rw [hm, Nat.add_sub_cancel]; rfl
    have hsub_b : d + (r + 1) - 1 = d + r := by omega
    have h_ih := ih (by omega)
    have hsub_u : 1 + (d + r) - d + 1 = 1 + (d + (r + 1)) - d := by omega
    have hsub_v : 1 + (d + r) - c + 1 = 1 + (d + (r + 1)) - c := by omega
    rw [hsub_b]
    calc bkEvacWord t (d + r) * bkIntervalWord t c d * bkEvacWord t (d + r)
        = bkAscProd t (d + r) *
            (bkEvacWord t (d + r - 1) * bkIntervalWord t c d * bkEvacWord t (d + r - 1)) *
            bkDescProd t (d + r) := by
            conv_lhs => lhs; lhs; rw [h_left]
            conv_lhs => rhs; rw [h_right]
            simp only [mul_assoc]
      _ = bkAscProd t (d + r) * bkIntervalWord t (1 + (d + r) - d) (1 + (d + r) - c) *
            bkDescProd t (d + r) := by rw [h_ih]
      _ = bkIntervalWord t (1 + (d + r) - d + 1) (1 + (d + r) - c + 1) :=
            bkAscProd_conj_bkIntervalWord h_inv h_comm (by omega) (by omega) (by omega) (by omega)
      _ = bkIntervalWord t (1 + (d + (r + 1)) - d) (1 + (d + (r + 1)) - c) := by
            rw [hsub_u, hsub_v]

/-- Subinterval conjugation identity $q_{a,b}(t) q_{c,d}(t) q_{a,b}(t) = q_{a+b-d, a+b-c}(t)$
for $1 \le a \le c < d \le b \le n$ under the right-angled Coxeter relations alone. -/
theorem bkIntervalWord_conj {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {a b c d : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hbn : b ≤ n) :
    bkIntervalWord t a b * bkIntervalWord t c d * bkIntervalWord t a b =
      bkIntervalWord t (a + b - d) (a + b - c) := by
  have step1 := bkEvacWord_conj_bkIntervalWord h_inv h_comm (by omega) hcd hdb hbn
  have hba : b - a = (1 + b - a) - 1 := by omega
  have step2 : bkEvacWord t (b - a) * bkIntervalWord t (1 + b - d) (1 + b - c) *
        bkEvacWord t (b - a) = bkIntervalWord t (1 + c - a) (1 + d - a) := by
    rw [hba, bkEvacWord_conj_bkIntervalWord h_inv h_comm (b := 1 + b - a)
      (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> omega
  have step3 : bkEvacWord t (b - 1) * bkIntervalWord t (1 + c - a) (1 + d - a) *
        bkEvacWord t (b - 1) = bkIntervalWord t (a + b - d) (a + b - c) := by
    rw [bkEvacWord_conj_bkIntervalWord h_inv h_comm (b := b)
      (by omega) (by omega) (by omega) hbn]
    congr 1 <;> omega
  calc bkIntervalWord t a b * bkIntervalWord t c d * bkIntervalWord t a b
      = bkEvacWord t (b - 1) * (bkEvacWord t (b - a) *
          (bkEvacWord t (b - 1) * bkIntervalWord t c d * bkEvacWord t (b - 1)) *
          bkEvacWord t (b - a)) * bkEvacWord t (b - 1) := by
          simp only [bkIntervalWord_def, mul_assoc]
    _ = bkEvacWord t (b - 1) * bkIntervalWord t (1 + c - a) (1 + d - a) *
          bkEvacWord t (b - 1) := by rw [step1, step2]
    _ = bkIntervalWord t (a + b - d) (a + b - c) := step3

/-- Universal-in-`ℕ` form of `bkEvacWord_eq_bkAscProd_mul`. -/
theorem bkEvacWord_eq_bkAscProd_mul_of_forall {t : ℕ → M}
    (h_comm : ∀ i j, i + 1 < j → t i * t j = t j * t i) {m : ℕ} (hm1 : 1 ≤ m) :
    bkEvacWord t m = bkAscProd t m * bkEvacWord t (m - 1) :=
  bkEvacWord_eq_bkAscProd_mul (n := m + 1) (fun i j _ hij _ ↦ h_comm i j hij) hm1 (by omega)

/-- Universal-in-`ℕ` form of `bkEvacWord_mul_self`. -/
theorem bkEvacWord_mul_self_of_forall {t : ℕ → M}
    (h_inv : ∀ i, t i * t i = 1) (h_comm : ∀ i j, i + 1 < j → t i * t j = t j * t i) (m : ℕ) :
    bkEvacWord t m * bkEvacWord t m = 1 :=
  bkEvacWord_mul_self (n := m + 1) (fun i _ _ ↦ h_inv i)
    (fun i j _ hij _ ↦ h_comm i j hij) (by omega)

/-- Universal-in-`ℕ` form of `bkIntervalWord_mul_self`. -/
theorem bkIntervalWord_mul_self_of_forall {t : ℕ → M}
    (h_inv : ∀ i, t i * t i = 1) (h_comm : ∀ i j, i + 1 < j → t i * t j = t j * t i)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    bkIntervalWord t j k * bkIntervalWord t j k = 1 :=
  bkIntervalWord_mul_self (n := k) (fun i _ _ ↦ h_inv i)
    (fun i j' _ hij _ ↦ h_comm i j' hij) hj hjk le_rfl

/-- Universal-in-`ℕ` form of `bkAscProd_conj_bkIntervalWord`. -/
theorem bkAscProd_conj_bkIntervalWord_of_forall {t : ℕ → M}
    (h_inv : ∀ i, t i * t i = 1) (h_comm : ∀ i j, i + 1 < j → t i * t j = t j * t i)
    {u v b : ℕ} (hu : 1 ≤ u) (huv : u < v) (hvb : v ≤ b) :
    bkAscProd t b * bkIntervalWord t u v * bkDescProd t b = bkIntervalWord t (u + 1) (v + 1) :=
  bkAscProd_conj_bkIntervalWord (n := b + 1) (fun i _ _ ↦ h_inv i)
    (fun i j _ hij _ ↦ h_comm i j hij) hu huv hvb (by omega)

/-- Universal-in-`ℕ` form of `bkEvacWord_conj_bkIntervalWord`. -/
theorem bkEvacWord_conj_bkIntervalWord_of_forall {t : ℕ → M}
    (h_inv : ∀ i, t i * t i = 1) (h_comm : ∀ i j, i + 1 < j → t i * t j = t j * t i)
    {c d b : ℕ} (hc : 1 ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    bkEvacWord t (b - 1) * bkIntervalWord t c d * bkEvacWord t (b - 1) =
      bkIntervalWord t (1 + b - d) (1 + b - c) :=
  bkEvacWord_conj_bkIntervalWord (n := b) (fun i _ _ ↦ h_inv i)
    (fun i j _ hij _ ↦ h_comm i j hij) hc hcd hdb le_rfl

/-- Universal-in-`ℕ` form of `bkIntervalWord_conj`. -/
theorem bkIntervalWord_conj_of_forall {t : ℕ → M}
    (h_inv : ∀ i, t i * t i = 1) (h_comm : ∀ i j, i + 1 < j → t i * t j = t j * t i)
    {a b c d : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    bkIntervalWord t a b * bkIntervalWord t c d * bkIntervalWord t a b =
      bkIntervalWord t (a + b - d) (a + b - c) :=
  bkIntervalWord_conj (n := b) (fun i _ _ ↦ h_inv i)
    (fun i j _ hij _ ↦ h_comm i j hij) ha hac hcd hdb le_rfl

end RightAngledIdentities

/-! ### Disjoint commutation and universal cactus homomorphisms from adjacent switches -/

section UniversalCactusLift
variable {M : Type*} [Monoid M]

private lemma comm_of_mul_self_and_sq_eq_one {x y : M}
    (hx : x * x = 1) (hy : y * y = 1) (hxy : (x * y) ^ 2 = 1) : x * y = y * x := by
  calc x * y
      = x * 1 * y := by rw [mul_one]
    _ = x * ((x * y) ^ 2) * y := by rw [hxy]
    _ = (x * x) * (y * x) * (y * y) := by rw [sq]; simp only [mul_assoc]
    _ = y * x := by rw [hx, one_mul, hy, mul_one]

/-- Under the right-angled Coxeter relations and $(t_i q_{j,k})^2 = 1$, $t_i$ commutes with
$q_{j,k}$ whenever $1 \le i$ and $i + 1 < j < k \le n$. -/
theorem comm_bkIntervalWord_of_sq_eq_one {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * bkIntervalWord t j k) ^ 2 = 1)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hkn : k ≤ n) :
    t i * bkIntervalWord t j k = bkIntervalWord t j k * t i :=
  comm_of_mul_self_and_sq_eq_one (h_inv i hi (by omega))
    (bkIntervalWord_mul_self h_inv h_comm (by omega) hjk hkn)
    (h_cactus i j k hi hij hjk hkn)

/-- Disjoint interval reversal words $q_{a,b}(t)$ and $q_{c,d}(t)$ commute whenever
$1 \le a$ and $b < c < d \le n$ (in particular for $1 \le a < b < c < d \le n$). -/
theorem bkIntervalWord_comm_of_lt {n : ℕ} {t : ℕ → M}
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * bkIntervalWord t j k) ^ 2 = 1)
    {a b c d : ℕ} (ha : 1 ≤ a) (hbc : b < c) (hcd : c < d) (hdn : d ≤ n) :
    bkIntervalWord t a b * bkIntervalWord t c d = bkIntervalWord t c d * bkIntervalWord t a b :=
  (commute_bkIntervalWord_of_forall (t := t) (g := bkIntervalWord t c d) ha
    (fun i h1 hib ↦ (comm_bkIntervalWord_of_sq_eq_one h_inv h_comm h_cactus
      h1 (by omega) hcd hdn).symm)).symm

end UniversalCactusLift
end CactusGroup

section CactusLiftOfAdjacent
variable {n : ℕ} {G : Type*} [Group G]

/-- Universal homomorphism `CactusOneIndexedGroup n →* G` induced by any adjacent-switch sequence
`t : ℕ → G` satisfying the Chmutov--Glick--Pylyavskyy relations, sending $\tilde{s}_{j,k} \mapsto
q_{j,k}(t)$. -/
@[expose] def CactusOneIndexedGroup.liftOfAdjacent (t : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * CactusGroup.bkIntervalWord t j k) ^ 2 = 1) :
    CactusOneIndexedGroup n →* G :=
  CactusOneIndexedGroup.lift
    (fun I ↦ CactusGroup.bkIntervalWord t I.left I.right)
    (fun I ↦ CactusGroup.bkIntervalWord_mul_self h_inv h_comm I.one_le_left I.lt I.right_le)
    (fun I J hdisj ↦ by
      have h_or : I.right < J.left ∨ J.right < I.left := by
        by_contra hc; push Not at hc
        rw [CactusOneIndexedInterval.isDisjoint_iff, Finset.disjoint_left] at hdisj
        have hm : max I.left J.left ≤ min I.right J.right := by
          have := I.lt; have := J.lt; omega
        exact hdisj (a := max I.left J.left)
          (Finset.mem_Icc.mpr ⟨le_max_left _ _, hm.trans (min_le_left _ _)⟩)
          (Finset.mem_Icc.mpr ⟨le_max_right _ _, hm.trans (min_le_right _ _)⟩)
      rcases h_or with hlt | hgt
      · exact CactusGroup.bkIntervalWord_comm_of_lt h_inv h_comm h_cactus
          I.one_le_left hlt J.lt J.right_le
      · exact (CactusGroup.bkIntervalWord_comm_of_lt h_inv h_comm h_cactus
          J.one_le_left hgt I.lt I.right_le).symm)
    (fun I J hsub ↦ by
      obtain ⟨hl, hr⟩ := (CactusOneIndexedInterval.isSubinterval_iff_le J I).mp hsub
      have hconj := CactusGroup.bkIntervalWord_conj h_inv h_comm
        I.one_le_left hl J.lt hr I.right_le
      have hI2 := CactusGroup.bkIntervalWord_mul_self h_inv h_comm
        I.one_le_left I.lt I.right_le
      calc CactusGroup.bkIntervalWord t I.left I.right *
              CactusGroup.bkIntervalWord t J.left J.right
          = CactusGroup.bkIntervalWord t I.left I.right *
              CactusGroup.bkIntervalWord t J.left J.right *
              (CactusGroup.bkIntervalWord t I.left I.right *
                CactusGroup.bkIntervalWord t I.left I.right) := by rw [hI2, mul_one]
        _ = (CactusGroup.bkIntervalWord t I.left I.right *
              CactusGroup.bkIntervalWord t J.left J.right *
              CactusGroup.bkIntervalWord t I.left I.right) *
              CactusGroup.bkIntervalWord t I.left I.right := by simp only [mul_assoc]
        _ = CactusGroup.bkIntervalWord t (I.conjInterval J hsub).left
              (I.conjInterval J hsub).right *
              CactusGroup.bkIntervalWord t I.left I.right := by
              rw [hconj, CactusOneIndexedInterval.conjInterval_left,
                CactusOneIndexedInterval.conjInterval_right])

@[simp, grind =] lemma CactusOneIndexedGroup.liftOfAdjacent_gen (t : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * CactusGroup.bkIntervalWord t j k) ^ 2 = 1)
    (I : CactusOneIndexedInterval n) :
    CactusOneIndexedGroup.liftOfAdjacent t h_inv h_comm h_cactus (CactusOneIndexedGroup.gen I) =
      CactusGroup.bkIntervalWord t I.left I.right :=
  CactusOneIndexedGroup.lift_gen _ _ _ _ I

/-- Universal homomorphism `CactusGroup n →* G` induced by any adjacent-switch sequence
`t : ℕ → G` satisfying the Chmutov--Glick--Pylyavskyy relations, sending $s_{[p,q]} \mapsto
q_{p+1, q+1}(t)$. -/
@[expose] def CactusGroup.liftOfAdjacent (t : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * CactusGroup.bkIntervalWord t j k) ^ 2 = 1) :
    CactusGroup n →* G :=
  (CactusOneIndexedGroup.liftOfAdjacent t h_inv h_comm h_cactus).comp (cactusToOneIndexed n)

@[simp, grind =] lemma CactusGroup.liftOfAdjacent_gen (t : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * CactusGroup.bkIntervalWord t j k) ^ 2 = 1)
    (J : CactusInterval n) :
    CactusGroup.liftOfAdjacent t h_inv h_comm h_cactus (CactusGroup.gen J) =
      CactusGroup.bkIntervalWord t (J.left.val + 1) (J.right.val + 1) := by
  simp [CactusGroup.liftOfAdjacent]

end CactusLiftOfAdjacent

/-! ### The presented adjacent-generator cactus group `CactusGroup.AdjGroup n` -/

namespace CactusGroup

section CactusAdjGroupDef

/-- Defining relations of the Chmutov--Glick--Pylyavskyy adjacent-generator presentation
$J_n^{\mathrm{adj}}$ in `FreeGroup (Fin (n - 1))`:
(1) $t_i^2 = 1$, (2) $(t_i t_j)^2 = 1$ for $|(i + 1) - (j + 1)| > 1$, and
(3) $(t_i q_{j,k})^2 = 1$ for $(i + 1) + 1 < j < k \le n$. -/
inductive AdjRel (n : ℕ) : FreeGroup (Fin (n - 1)) → Prop
  | invol (i : Fin (n - 1)) : AdjRel n (FreeGroup.of i ^ 2)
  | comm (i j : Fin (n - 1)) (h : 1 < |((i.val + 1 : ℤ) - (j.val + 1 : ℤ))|) :
      AdjRel n ((FreeGroup.of i * FreeGroup.of j) ^ 2)
  | cactus (i : Fin (n - 1)) (j k : ℕ)
      (hij : (i.val + 1) + 1 < j) (hjk : j < k) (hkn : k ≤ n) :
      AdjRel n ((FreeGroup.of i *
        bkIntervalWord (extendFinAdjSeq FreeGroup.of) j k) ^ 2)

/-- Relation set of `CactusGroup.AdjGroup n` in `FreeGroup (Fin (n - 1))`. -/
@[expose] def adjRelSet (n : ℕ) : Set (FreeGroup (Fin (n - 1))) := Set.ofPred (AdjRel n)

lemma adjRelSet_def (n : ℕ) : adjRelSet n = Set.ofPred (AdjRel n) := rfl

@[simp, grind =] lemma mem_adjRelSet_iff (n : ℕ) (w : FreeGroup (Fin (n - 1))) :
    w ∈ adjRelSet n ↔ AdjRel n w := Iff.rfl

/-- The Chmutov--Glick--Pylyavskyy adjacent-generator cactus group $J_n^{\mathrm{adj}}$ on
$n - 1$ generators $t_1, \dots, t_{n-1}$. -/
@[expose] def AdjGroup (n : ℕ) : Type := PresentedGroup (adjRelSet n)

namespace AdjGroup

/-- Group structure on `CactusGroup.AdjGroup n` inherited from `PresentedGroup`. -/
instance instGroup {n : ℕ} : Group (AdjGroup n) :=
  inferInstanceAs (Group (PresentedGroup (adjRelSet n)))

/-- Canonical `0`-indexed generator `gen i` ($i \in \mathrm{Fin}\;(n - 1)$, representing
$t_{i+1}$) of `CactusGroup.AdjGroup n`. -/
@[expose] def gen {n : ℕ} (i : Fin (n - 1)) : AdjGroup n :=
  PresentedGroup.of (rels := adjRelSet n) i

lemma gen_def {n : ℕ} (i : Fin (n - 1)) :
    gen i = PresentedGroup.of (rels := adjRelSet n) i := rfl

@[ext] lemma hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : AdjGroup n →* G}
    (h : ∀ i : Fin (n - 1), φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext (rels := adjRelSet n) h

lemma closure_range_gen (n : ℕ) : Subgroup.closure (Set.range (gen (n := n))) = ⊤ :=
  PresentedGroup.closure_range_of (adjRelSet n)

/-- `CactusGroup.AdjGroup n` is finitely generated for every $n \in \mathbb{N}$. -/
instance instFG (n : ℕ) : Group.FG (AdjGroup n) :=
  Group.isMulFG_iff_finite.mpr ⟨Set.range gen, Set.finite_range _, closure_range_gen n⟩

/-- The `1`-indexed generator sequence `t n : ℕ → CactusGroup.AdjGroup n`, equal to
`gen ⟨i - 1, _⟩` for `1 ≤ i < n` and `1` otherwise. -/
@[expose] def t (n : ℕ) (i : ℕ) : AdjGroup n := extendFinAdjSeq (gen (n := n)) i

lemma t_def (n : ℕ) (i : ℕ) : t n i = extendFinAdjSeq (gen (n := n)) i := rfl

lemma t_of_bounds {n i : ℕ} (h1 : 1 ≤ i) (hn : i < n) : t n i = gen ⟨i - 1, by omega⟩ :=
  extendFinAdjSeq_of_bounds gen h1 hn

@[simp, grind =] lemma t_succ_val {n : ℕ} (i : Fin (n - 1)) : t n (i.val + 1) = gen i :=
  extendFinAdjSeq_succ_val gen i

@[simp, grind =] lemma t_zero (n : ℕ) : t n 0 = 1 := extendFinAdjSeq_zero gen

lemma t_of_le {n i : ℕ} (hi : n ≤ i) : t n i = 1 := extendFinAdjSeq_of_le gen hi

/-- Universal property of `CactusGroup.AdjGroup n` on `Fin (n - 1) → G`. -/
@[expose] def lift {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (h_invol : ∀ i : Fin (n - 1), f i ^ 2 = 1)
    (h_comm : ∀ i j : Fin (n - 1),
      1 < |((i.val + 1 : ℤ) - (j.val + 1 : ℤ))| → (f i * f j) ^ 2 = 1)
    (h_cactus : ∀ (i : Fin (n - 1)) (j k : ℕ),
      (i.val + 1) + 1 < j → j < k → k ≤ n →
        (f i * bkIntervalWord (extendFinAdjSeq f) j k) ^ 2 = 1) :
    AdjGroup n →* G :=
  PresentedGroup.toGroup (rels := adjRelSet n) (f := f) <| by
    rintro r (⟨i⟩ | ⟨i, j, hij⟩ | ⟨i, j, k, hij, hjk, hkn⟩)
    · simpa using h_invol i
    · simpa using h_comm i j hij
    · simpa using h_cactus i j k hij hjk hkn

@[simp, grind =] lemma lift_gen {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (h_invol : ∀ i : Fin (n - 1), f i ^ 2 = 1)
    (h_comm : ∀ i j : Fin (n - 1),
      1 < |((i.val + 1 : ℤ) - (j.val + 1 : ℤ))| → (f i * f j) ^ 2 = 1)
    (h_cactus : ∀ (i : Fin (n - 1)) (j k : ℕ),
      (i.val + 1) + 1 < j → j < k → k ≤ n →
        (f i * bkIntervalWord (extendFinAdjSeq f) j k) ^ 2 = 1)
    (i : Fin (n - 1)) :
    lift f h_invol h_comm h_cactus (gen i) = f i := PresentedGroup.toGroup.of _

/-- `1`-indexed universal property of `CactusGroup.AdjGroup n` lifting a sequence `s : ℕ → G`
satisfying $s_i^2 = 1$ ($1 \le i < n$), $s_i s_j = s_j s_i$ ($1 \le i$ and $i + 1 < j < n$), and
$(s_i q_{j,k}(s))^2 = 1$ ($1 \le i$ and $i + 1 < j < k \le n$). -/
@[expose] def liftSeq {n : ℕ} {G : Type*} [Group G] (s : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → s i * s i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → s i * s j = s j * s i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (s i * bkIntervalWord s j k) ^ 2 = 1) :
    AdjGroup n →* G :=
  lift (fun i ↦ s (i.val + 1))
    (fun i ↦ by rw [sq]; exact h_inv (i.val + 1) (by omega) (by have := i.isLt; omega))
    (fun i j hij ↦ by
      have hi_lt : i.val + 1 < n := by have := i.isLt; omega
      have hj_lt : j.val + 1 < n := by have := j.isLt; omega
      have hcomm_ij : s (i.val + 1) * s (j.val + 1) = s (j.val + 1) * s (i.val + 1) := by
        have h_or : (i.val + 1) + 1 < j.val + 1 ∨ (j.val + 1) + 1 < i.val + 1 := by
          rcases lt_abs.mp hij with h1 | h2 <;> omega
        rcases h_or with hlt | hgt
        · exact h_comm (i.val + 1) (j.val + 1) (by omega) hlt hj_lt
        · exact (h_comm (j.val + 1) (i.val + 1) (by omega) hgt hi_lt).symm
      calc (s (i.val + 1) * s (j.val + 1)) ^ 2
          = s (i.val + 1) * (s (j.val + 1) * s (i.val + 1)) * s (j.val + 1) := by
              rw [sq]; simp only [mul_assoc]
        _ = (s (i.val + 1) * s (i.val + 1)) * (s (j.val + 1) * s (j.val + 1)) := by
              rw [← hcomm_ij]; simp only [mul_assoc]
        _ = 1 := by rw [h_inv _ (by omega) hi_lt, h_inv _ (by omega) hj_lt, mul_one])
    (fun i j k hij hjk hkn ↦ by
      have hcongr : bkIntervalWord
            (extendFinAdjSeq (fun r : Fin (n - 1) ↦ s (r.val + 1))) j k =
          bkIntervalWord s j k :=
        bkIntervalWord_congr (by omega) (fun m hm1 hmk ↦ by
          rw [extendFinAdjSeq_of_bounds _ hm1 (by omega)]
          exact congr_arg s (Nat.sub_add_cancel hm1))
      rw [hcongr]
      exact h_cactus (i.val + 1) j k (by omega) hij hjk hkn)

@[simp, grind =] lemma liftSeq_gen {n : ℕ} {G : Type*} [Group G] (s : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → s i * s i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → s i * s j = s j * s i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (s i * bkIntervalWord s j k) ^ 2 = 1)
    (i : Fin (n - 1)) :
    liftSeq s h_inv h_comm h_cactus (gen i) = s (i.val + 1) := lift_gen _ _ _ _ i

lemma liftSeq_t {n : ℕ} {G : Type*} [Group G] (s : ℕ → G)
    (h_inv : ∀ i, 1 ≤ i → i < n → s i * s i = 1)
    (h_comm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → s i * s j = s j * s i)
    (h_cactus : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (s i * bkIntervalWord s j k) ^ 2 = 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    liftSeq s h_inv h_comm h_cactus (t n i) = s i := by
  rw [t_of_bounds hi1 hin, liftSeq_gen]
  exact congr_arg s (Nat.sub_add_cancel hi1)

@[simp, grind =] lemma gen_sq {n : ℕ} (i : Fin (n - 1)) : gen i ^ 2 = 1 :=
  (map_pow (PresentedGroup.mk (adjRelSet n)) _ 2).symm.trans
    (PresentedGroup.one_of_mem (AdjRel.invol i))

@[simp, grind =] lemma gen_mul_self {n : ℕ} (i : Fin (n - 1)) : gen i * gen i = 1 := by
  rw [← sq, gen_sq]

@[simp, grind =] lemma gen_inv {n : ℕ} (i : Fin (n - 1)) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

@[simp, grind =] lemma t_mul_self (n i : ℕ) : t n i * t n i = 1 := by
  rw [t_def, extendFinAdjSeq_def]
  split_ifs with h
  · exact gen_mul_self _
  · exact mul_one 1

@[simp, grind =] lemma t_sq (n i : ℕ) : t n i ^ 2 = 1 := by rw [sq, t_mul_self]

@[simp, grind =] lemma t_inv (n i : ℕ) : (t n i)⁻¹ = t n i :=
  inv_eq_of_mul_eq_one_right (t_mul_self n i)

lemma gen_mul_gen_sq {n : ℕ} {i j : Fin (n - 1)}
    (h : 1 < |((i.val + 1 : ℤ) - (j.val + 1 : ℤ))|) : (gen i * gen j) ^ 2 = 1 := by
  have hmk : PresentedGroup.mk (adjRelSet n) ((FreeGroup.of i * FreeGroup.of j) ^ 2) = 1 :=
    PresentedGroup.one_of_mem (AdjRel.comm i j h)
  rw [map_pow, map_mul] at hmk
  exact hmk

/-- Non-adjacent generators `t n i` and `t n j` commute for `1 ≤ i`, `i + 1 < j`, `j < n`. -/
theorem t_comm_of_lt {n i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 < j) (hjn : j < n) :
    t n i * t n j = t n j * t n i := by
  let fi : Fin (n - 1) := ⟨i - 1, by omega⟩
  let fj : Fin (n - 1) := ⟨j - 1, by omega⟩
  have habs : 1 < |((fi.val + 1 : ℤ) - (fj.val + 1 : ℤ))| := by
    rw [lt_abs]; right; change 1 < -(((i - 1 : ℕ) + 1 : ℤ) - ((j - 1 : ℕ) + 1 : ℤ)); omega
  rw [t_of_bounds hi (by omega), t_of_bounds (by omega) hjn]
  change gen fi * gen fj = gen fj * gen fi
  have hsq := gen_mul_gen_sq habs
  calc gen fi * gen fj
      = gen fi * 1 * gen fj := by rw [mul_one]
    _ = gen fi * ((gen fi * gen fj) ^ 2) * gen fj := by rw [hsq]
    _ = (gen fi * gen fi) * (gen fj * gen fi) * (gen fj * gen fj) := by
          rw [sq]; simp only [mul_assoc]
    _ = gen fj * gen fi := by rw [gen_mul_self, one_mul, gen_mul_self, mul_one]

/-- Defining relation $(t_i q_{j,k}(t))^2 = 1$ in `CactusGroup.AdjGroup n` for `1 ≤ i` and
`i + 1 < j < k ≤ n`. -/
theorem t_mul_bkIntervalWord_sq {n i j k : ℕ}
    (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hkn : k ≤ n) :
    (t n i * bkIntervalWord (t n) j k) ^ 2 = 1 := by
  let fi : Fin (n - 1) := ⟨i - 1, by omega⟩
  have hij' : (fi.val + 1) + 1 < j := by change (i - 1) + 1 + 1 < j; omega
  have hmk : PresentedGroup.mk (adjRelSet n)
      ((FreeGroup.of fi *
        bkIntervalWord (extendFinAdjSeq FreeGroup.of) j k) ^ 2) = 1 :=
    PresentedGroup.one_of_mem (AdjRel.cactus fi j k hij' hjk hkn)
  rw [map_pow, map_mul, MonoidHom.map_bkIntervalWord] at hmk
  have hseq : (fun m ↦ PresentedGroup.mk (adjRelSet n)
      (extendFinAdjSeq FreeGroup.of m)) = t n := by
    ext m; rw [MonoidHom.map_extendFinAdjSeq]; rfl
  rw [hseq] at hmk
  rw [t_of_bounds hi (by omega)]
  exact hmk

end AdjGroup
end CactusAdjGroupDef
end CactusGroup

/-! ### Inverse homomorphism and canonical equivalence with `CactusOneIndexedGroup` -/

namespace CactusOneIndexedGroup

section InverseConstruction

private def intervalGen (n a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    CactusOneIndexedGroup n := gen ⟨a, b, ha, hab, hb⟩

private lemma intervalGen_mul_self {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    intervalGen n a b ha hab hb * intervalGen n a b ha hab hb = 1 := gen_mul_gen_self _

private lemma intervalGen_mul_eq_conj {n a b c d : ℕ}
    (ha : 1 ≤ a) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hb : b ≤ n) :
    intervalGen n a b ha (by omega) hb * intervalGen n c d (by omega) hcd (by omega) =
      intervalGen n (a + b - d) (a + b - c) (by omega) (by omega) (by omega) *
        intervalGen n a b ha (by omega) hb := by
  let I : CactusOneIndexedInterval n := ⟨a, b, ha, by omega, hb⟩
  let J : CactusOneIndexedInterval n := ⟨c, d, by omega, hcd, by omega⟩
  have hsub : J.IsSubinterval I :=
    (CactusOneIndexedInterval.isSubinterval_iff_le J I).mpr ⟨hac, hdb⟩
  exact gen_mul_eq_conj_mul_gen hsub

private lemma intervalGen_comm_of_lt {n a b c d : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ n) :
    intervalGen n a b ha hab (by omega) * intervalGen n c d (by omega) hcd hd =
      intervalGen n c d (by omega) hcd hd * intervalGen n a b ha hab (by omega) := by
  let I : CactusOneIndexedInterval n := ⟨a, b, ha, hab, by omega⟩
  let J : CactusOneIndexedInterval n := ⟨c, d, by omega, hcd, hd⟩
  have hdisj : I.IsDisjoint J := by
    rw [CactusOneIndexedInterval.isDisjoint_iff, Finset.disjoint_left]
    intro x hxI hxJ
    rw [Finset.mem_Icc] at hxI hxJ
    change a ≤ x ∧ x ≤ b at hxI; change c ≤ x ∧ x ≤ d at hxJ; omega
  exact gen_mul_comm_of_isDisjoint hdisj

/-- Prefix reversal element $\sigma_r \in J_n^{(1)}$, equal to $\tilde{s}_{1,r}$ for $2 \le r \le n$
and $1$ otherwise (so $\sigma_0 = \sigma_1 = 1$). -/
@[expose] def prefixGen (n r : ℕ) : CactusOneIndexedGroup n :=
  if h : 2 ≤ r ∧ r ≤ n then gen ⟨1, r, by omega, by omega, h.2⟩ else 1

lemma prefixGen_def (n r : ℕ) :
    prefixGen n r = if h : 2 ≤ r ∧ r ≤ n then gen ⟨1, r, by omega, by omega, h.2⟩ else 1 := rfl

lemma prefixGen_of_bounds {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    prefixGen n r = gen ⟨1, r, by omega, by omega, hrn⟩ := dite_eq_left ⟨hr2, hrn⟩

lemma prefixGen_of_le_one (n : ℕ) {r : ℕ} (hr : r ≤ 1) : prefixGen n r = 1 :=
  dite_eq_right (by omega)

@[simp, grind =] lemma prefixGen_zero (n : ℕ) : prefixGen n 0 = 1 :=
  prefixGen_of_le_one n (by omega)

@[simp, grind =] lemma prefixGen_one (n : ℕ) : prefixGen n 1 = 1 := prefixGen_of_le_one n le_rfl

@[simp, grind =] lemma prefixGen_mul_self (n r : ℕ) : prefixGen n r * prefixGen n r = 1 := by
  rw [prefixGen_def]; split_ifs with h
  · exact gen_mul_gen_self _
  · exact mul_one 1

private lemma prefixGen_eq_intervalGen {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    prefixGen n r = intervalGen n 1 r (by omega) (by omega) hrn := prefixGen_of_bounds hr2 hrn

/-- Berenstein--Kirillov switch element $\tau_i = \sigma_i \sigma_{i+1} \sigma_i \sigma_{i-1} \in
J_n^{(1)}$, equal to $\tilde{s}_{1,2}$ for $i = 1$ ($2 \le n$) and
$\tilde{s}_{1,i} \tilde{s}_{1,i+1} \tilde{s}_{1,i} \tilde{s}_{1,i-1}$ for $2 \le i < n$ (with
$\tilde{s}_{1,1} = 1$). -/
@[expose] def adjSwitch (n i : ℕ) : CactusOneIndexedGroup n :=
  prefixGen n i * prefixGen n (i + 1) * prefixGen n i * prefixGen n (i - 1)

lemma adjSwitch_def (n i : ℕ) :
    adjSwitch n i = prefixGen n i * prefixGen n (i + 1) * prefixGen n i * prefixGen n (i - 1) :=
  rfl

lemma adjSwitch_one {n : ℕ} (hn : 2 ≤ n) : adjSwitch n 1 = gen ⟨1, 2, by omega, by omega, hn⟩ := by
  simp [adjSwitch_def, prefixGen_of_bounds (by omega) hn]

/-- Every switch element `adjSwitch n i` with `1 ≤ i < n` is an involution in
`CactusOneIndexedGroup n`. -/
theorem adjSwitch_mul_self {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    adjSwitch n i * adjSwitch n i = 1 := by
  rcases lt_trichotomy i 2 with hi_lt | rfl | hi_gt
  · obtain rfl : i = 1 := by omega
    simp [adjSwitch_def]
  · calc adjSwitch n 2 * adjSwitch n 2
        = prefixGen n 2 * prefixGen n 3 * (prefixGen n 2 * prefixGen n 2) *
            prefixGen n 3 * prefixGen n 2 := by
            simp only [adjSwitch_def, show (2 : ℕ) - 1 = 1 from rfl, prefixGen_one, mul_one,
              mul_assoc]
      _ = prefixGen n 2 * (prefixGen n 3 * prefixGen n 3) * prefixGen n 2 := by
            rw [prefixGen_mul_self, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [prefixGen_mul_self, mul_one, prefixGen_mul_self]
  · have hp_i := prefixGen_eq_intervalGen (n := n) (r := i) (by omega) (by omega)
    have hp_i1 := prefixGen_eq_intervalGen (n := n) (r := i + 1) (by omega) (by omega)
    have hp_im1 := prefixGen_eq_intervalGen (n := n) (r := i - 1) (by omega) (by omega)
    set s1i := intervalGen n 1 i (by omega) (by omega) (by omega)
    set s1ip1 := intervalGen n 1 (i + 1) (by omega) (by omega) (by omega)
    set s1im1 := intervalGen n 1 (i - 1) (by omega) (by omega) (by omega)
    set s2i := intervalGen n 2 i (by omega) (by omega) (by omega)
    have hconj1 : s1i * s1im1 = s2i * s1i := by
      have h := intervalGen_mul_eq_conj (n := n) (a := 1) (b := i) (c := 1) (d := i - 1)
        (by omega) le_rfl (by omega) (by omega) (by omega)
      have e1 : 1 + i - (i - 1) = 2 := by omega
      have e2 : 1 + i - 1 = i := by omega
      simpa only [e1, e2] using h
    have hcomm2 : s1ip1 * s2i = s2i * s1ip1 := by
      have h := intervalGen_mul_eq_conj (n := n) (a := 1) (b := i + 1) (c := 2) (d := i)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have e1 : 1 + (i + 1) - i = 2 := by omega
      have e2 : 1 + (i + 1) - 2 = i := by omega
      simpa only [e1, e2] using h
    have h_alt : adjSwitch n i = s1i * s1ip1 * s2i * s1i := by
      rw [adjSwitch_def, hp_i, hp_i1, hp_im1]
      calc s1i * s1ip1 * s1i * s1im1
          = s1i * s1ip1 * (s1i * s1im1) := by simp only [mul_assoc]
        _ = s1i * s1ip1 * s2i * s1i := by rw [hconj1]; simp only [mul_assoc]
    rw [h_alt]
    calc (s1i * s1ip1 * s2i * s1i) * (s1i * s1ip1 * s2i * s1i)
        = s1i * s1ip1 * s2i * (s1i * s1i) * s1ip1 * s2i * s1i := by simp only [mul_assoc]
      _ = s1i * s1ip1 * (s2i * s1ip1) * s2i * s1i := by
            rw [intervalGen_mul_self, mul_one]; simp only [mul_assoc]
      _ = s1i * (s1ip1 * s1ip1) * (s2i * s2i) * s1i := by rw [← hcomm2]; simp only [mul_assoc]
      _ = 1 := by
            rw [intervalGen_mul_self, intervalGen_mul_self, mul_one, mul_one, intervalGen_mul_self]

private lemma adjSwitch_comm_prefixGen {n j r : ℕ} (hj3 : 3 ≤ j) (hjn : j < n) (hr : r ≤ j - 1) :
    adjSwitch n j * prefixGen n r = prefixGen n r * adjSwitch n j := by
  by_cases hr1 : r ≤ 1
  · rw [prefixGen_of_le_one n hr1, mul_one, one_mul]
  · have hp_r := prefixGen_eq_intervalGen (n := n) (r := r) (by omega) (by omega)
    have hp_jm1 := prefixGen_eq_intervalGen (n := n) (r := j - 1) (by omega) (by omega)
    have hp_j := prefixGen_eq_intervalGen (n := n) (r := j) (by omega) (by omega)
    have hp_jp1 := prefixGen_eq_intervalGen (n := n) (r := j + 1) (by omega) (by omega)
    set s1r := intervalGen n 1 r (by omega) (by omega) (by omega)
    set s1jm1 := intervalGen n 1 (j - 1) (by omega) (by omega) (by omega)
    set s1j := intervalGen n 1 j (by omega) (by omega) (by omega)
    set s1jp1 := intervalGen n 1 (j + 1) (by omega) (by omega) (by omega)
    set sjr := intervalGen n (j - r) (j - 1) (by omega) (by omega) (by omega)
    set s2r1 := intervalGen n 2 (r + 1) (by omega) (by omega) (by omega)
    set sj1r := intervalGen n (j + 1 - r) j (by omega) (by omega) (by omega)
    have step1 : s1jm1 * s1r = sjr * s1jm1 := by
      have h := intervalGen_mul_eq_conj (n := n) (a := 1) (b := j - 1) (c := 1) (d := r)
        (by omega) le_rfl (by omega) hr (by omega)
      have e1 : 1 + (j - 1) - r = j - r := by omega
      have e2 : 1 + (j - 1) - 1 = j - 1 := by omega
      simpa only [e1, e2] using h
    have step2 : s1j * sjr = s2r1 * s1j := by
      have h := intervalGen_mul_eq_conj (n := n) (a := 1) (b := j) (c := j - r) (d := j - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have e1 : 1 + j - (j - 1) = 2 := by omega
      have e2 : 1 + j - (j - r) = r + 1 := by omega
      simpa only [e1, e2] using h
    have step3 : s1jp1 * s2r1 = sj1r * s1jp1 := by
      have h := intervalGen_mul_eq_conj (n := n) (a := 1) (b := j + 1) (c := 2) (d := r + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have e1 : 1 + (j + 1) - (r + 1) = j + 1 - r := by omega
      have e2 : 1 + (j + 1) - 2 = j := by omega
      simpa only [e1, e2] using h
    have step4 : s1j * sj1r = s1r * s1j := by
      have h := intervalGen_mul_eq_conj (n := n) (a := 1) (b := j) (c := j + 1 - r) (d := j)
        (by omega) (by omega) (by omega) le_rfl (by omega)
      have e1 : 1 + j - j = 1 := by omega
      have e2 : 1 + j - (j + 1 - r) = r := by omega
      simpa only [e1, e2] using h
    rw [adjSwitch_def, hp_r, hp_jm1, hp_j, hp_jp1]
    calc s1j * s1jp1 * s1j * s1jm1 * s1r
        = s1j * s1jp1 * s1j * (s1jm1 * s1r) := by simp only [mul_assoc]
      _ = s1j * s1jp1 * (s1j * sjr) * s1jm1 := by rw [step1]; simp only [mul_assoc]
      _ = s1j * (s1jp1 * s2r1) * s1j * s1jm1 := by rw [step2]; simp only [mul_assoc]
      _ = (s1j * sj1r) * s1jp1 * s1j * s1jm1 := by rw [step3]; simp only [mul_assoc]
      _ = s1r * (s1j * s1jp1 * s1j * s1jm1) := by rw [step4]; simp only [mul_assoc]

/-- Non-adjacent switch elements `adjSwitch n i` and `adjSwitch n j` commute whenever `1 ≤ i` and
`i + 1 < j < n`. -/
theorem adjSwitch_comm_of_lt {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i + 1 < j) (hjn : j < n) :
    adjSwitch n i * adjSwitch n j = adjSwitch n j * adjSwitch n i := by
  have hj3 : 3 ≤ j := by omega
  have c1 := adjSwitch_comm_prefixGen hj3 hjn (r := i) (by omega)
  have c2 := adjSwitch_comm_prefixGen hj3 hjn (r := i + 1) (by omega)
  have c3 := adjSwitch_comm_prefixGen hj3 hjn (r := i - 1) (by omega)
  calc adjSwitch n i * adjSwitch n j
      = prefixGen n i * prefixGen n (i + 1) * prefixGen n i *
          (prefixGen n (i - 1) * adjSwitch n j) := by simp only [adjSwitch_def, mul_assoc]
    _ = prefixGen n i * prefixGen n (i + 1) * (prefixGen n i * adjSwitch n j) *
          prefixGen n (i - 1) := by rw [← c3]; simp only [mul_assoc]
    _ = prefixGen n i * (prefixGen n (i + 1) * adjSwitch n j) * prefixGen n i *
          prefixGen n (i - 1) := by rw [← c1]; simp only [mul_assoc]
    _ = (prefixGen n i * adjSwitch n j) * prefixGen n (i + 1) * prefixGen n i *
          prefixGen n (i - 1) := by rw [← c2]; simp only [mul_assoc]
    _ = adjSwitch n j * adjSwitch n i := by rw [← c1]; simp only [adjSwitch_def, mul_assoc]

/-- Telescoping of `bkDescProd` on `adjSwitch n`: $d_m(\tau) = \sigma_m \sigma_{m+1}$ for all
`m : ℕ`. -/
theorem bkDescProd_adjSwitch (n m : ℕ) :
    CactusGroup.bkDescProd (adjSwitch n) m = prefixGen n m * prefixGen n (m + 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [CactusGroup.bkDescProd_succ, ih, adjSwitch_def, Nat.add_sub_cancel]
    calc prefixGen n (r + 1) * prefixGen n (r + 2) * prefixGen n (r + 1) * prefixGen n r *
            (prefixGen n r * prefixGen n (r + 1))
        = prefixGen n (r + 1) * prefixGen n (r + 2) * prefixGen n (r + 1) *
            (prefixGen n r * prefixGen n r) * prefixGen n (r + 1) := by simp only [mul_assoc]
      _ = prefixGen n (r + 1) * prefixGen n (r + 2) *
            (prefixGen n (r + 1) * prefixGen n (r + 1)) := by
            rw [prefixGen_mul_self, mul_one]; simp only [mul_assoc]
      _ = prefixGen n (r + 1) * prefixGen n (r + 2) := by rw [prefixGen_mul_self, mul_one]

/-- Telescoping of `bkEvacWord` on `adjSwitch n`: $q_m(\tau) = \sigma_{m+1}$ for all `m : ℕ`. -/
theorem bkEvacWord_adjSwitch (n m : ℕ) :
    CactusGroup.bkEvacWord (adjSwitch n) m = prefixGen n (m + 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [CactusGroup.bkEvacWord_succ, ih, bkDescProd_adjSwitch, ← mul_assoc,
      prefixGen_mul_self, one_mul]

/-- Evaluating `bkIntervalWord` on `adjSwitch n` recovers $\tilde{s}_{j,k}$ for every
`1 ≤ j < k ≤ n`. -/
theorem bkIntervalWord_adjSwitch {n j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkn : k ≤ n) :
    CactusGroup.bkIntervalWord (adjSwitch n) j k = gen ⟨j, k, hj, hjk, hkn⟩ := by
  rw [CactusGroup.bkIntervalWord_def, bkEvacWord_adjSwitch, bkEvacWord_adjSwitch]
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1]
  have hp_k := prefixGen_eq_intervalGen (n := n) (r := k) (by omega) hkn
  have hp_kj := prefixGen_eq_intervalGen (n := n) (r := k - j + 1) (by omega) (by omega)
  rw [hp_k, hp_kj]
  set s1k := intervalGen n 1 k (by omega) (by omega) hkn
  set s1kj := intervalGen n 1 (k - j + 1) (by omega) (by omega) (by omega)
  have hconj := intervalGen_mul_eq_conj (n := n) (a := 1) (b := k) (c := 1) (d := k - j + 1)
    (by omega) le_rfl (by omega) (by omega) hkn
  have e1 : 1 + k - (k - j + 1) = j := by omega
  have e2 : 1 + k - 1 = k := by omega
  calc s1k * s1kj * s1k
      = intervalGen n (1 + k - (k - j + 1)) (1 + k - 1) (by omega) (by omega) (by omega) *
          (s1k * s1k) := by rw [hconj, mul_assoc]
    _ = gen ⟨j, k, hj, hjk, hkn⟩ := by
          rw [intervalGen_mul_self, mul_one]
          change gen ⟨1 + k - (k - j + 1), 1 + k - 1, _, _, _⟩ = gen ⟨j, k, hj, hjk, hkn⟩
          congr 1; ext <;> simp [e1, e2]

private lemma prefixGen_comm_intervalGen_of_lt {n r j k : ℕ}
    (hrj : r < j) (hjk : j < k) (hkn : k ≤ n) :
    prefixGen n r * intervalGen n j k (by omega) hjk hkn =
      intervalGen n j k (by omega) hjk hkn * prefixGen n r := by
  by_cases hr1 : r ≤ 1
  · rw [prefixGen_of_le_one n hr1, one_mul, mul_one]
  · rw [prefixGen_eq_intervalGen (by omega) (by omega)]
    exact intervalGen_comm_of_lt (by omega) (by omega) hrj hjk hkn

/-- Cactus commutation relation $(\tau_i q_{j,k}(\tau))^2 = 1$ in `CactusOneIndexedGroup n` for
`1 ≤ i` and `i + 1 < j < k ≤ n`. -/
theorem adjSwitch_mul_bkIntervalWord_sq {n i j k : ℕ}
    (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hkn : k ≤ n) :
    (adjSwitch n i * CactusGroup.bkIntervalWord (adjSwitch n) j k) ^ 2 = 1 := by
  rw [bkIntervalWord_adjSwitch (by omega) hjk hkn]
  change (adjSwitch n i * intervalGen n j k (by omega) hjk hkn) ^ 2 = 1
  set s := intervalGen n j k (by omega) hjk hkn
  have c1 : prefixGen n i * s = s * prefixGen n i :=
    prefixGen_comm_intervalGen_of_lt (by omega) hjk hkn
  have c2 : prefixGen n (i + 1) * s = s * prefixGen n (i + 1) :=
    prefixGen_comm_intervalGen_of_lt hij hjk hkn
  have c3 : prefixGen n (i - 1) * s = s * prefixGen n (i - 1) :=
    prefixGen_comm_intervalGen_of_lt (by omega) hjk hkn
  have hcomm : adjSwitch n i * s = s * adjSwitch n i := by
    calc adjSwitch n i * s
        = prefixGen n i * prefixGen n (i + 1) * prefixGen n i * (prefixGen n (i - 1) * s) := by
            simp only [adjSwitch_def, mul_assoc]
      _ = prefixGen n i * prefixGen n (i + 1) * (prefixGen n i * s) * prefixGen n (i - 1) := by
            rw [c3]; simp only [mul_assoc]
      _ = prefixGen n i * (prefixGen n (i + 1) * s) * prefixGen n i * prefixGen n (i - 1) := by
            rw [c1]; simp only [mul_assoc]
      _ = (prefixGen n i * s) * prefixGen n (i + 1) * prefixGen n i * prefixGen n (i - 1) := by
            rw [c2]; simp only [mul_assoc]
      _ = s * adjSwitch n i := by rw [c1]; simp only [adjSwitch_def, mul_assoc]
  calc (adjSwitch n i * s) ^ 2
      = adjSwitch n i * (s * adjSwitch n i) * s := by rw [sq]; simp only [mul_assoc]
    _ = (adjSwitch n i * adjSwitch n i) * (s * s) := by rw [← hcomm]; simp only [mul_assoc]
    _ = 1 := by rw [adjSwitch_mul_self hi (by omega), intervalGen_mul_self, mul_one]

end InverseConstruction
end CactusOneIndexedGroup

section MainEquivalences

/-- Forward homomorphism `CactusOneIndexedGroup n →* CactusGroup.AdjGroup n` sending
$\tilde{s}_{j,k} \mapsto q_{j,k}(t)$. -/
@[expose] def CactusOneIndexedGroup.toAdj (n : ℕ) :
    CactusOneIndexedGroup n →* CactusGroup.AdjGroup n :=
  CactusOneIndexedGroup.liftOfAdjacent (CactusGroup.AdjGroup.t n)
    (fun i _ _ ↦ CactusGroup.AdjGroup.t_mul_self n i)
    (fun _ _ hi hij hjn ↦ CactusGroup.AdjGroup.t_comm_of_lt hi hij hjn)
    (fun _ _ _ hi hij hjk hkn ↦ CactusGroup.AdjGroup.t_mul_bkIntervalWord_sq hi hij hjk hkn)

@[simp, grind =] lemma CactusOneIndexedGroup.toAdj_gen (n : ℕ)
    (I : CactusOneIndexedInterval n) :
    CactusOneIndexedGroup.toAdj n (CactusOneIndexedGroup.gen I) =
      CactusGroup.bkIntervalWord (CactusGroup.AdjGroup.t n) I.left I.right :=
  CactusOneIndexedGroup.liftOfAdjacent_gen _ _ _ _ I

/-- Inverse homomorphism `CactusGroup.AdjGroup n →* CactusOneIndexedGroup n` sending
$t_i \mapsto \tau_i = \tilde{s}_{1,i} \tilde{s}_{1,i+1} \tilde{s}_{1,i} \tilde{s}_{1,i-1}$
(with $\tilde{s}_{1,1} = 1$). -/
@[expose] def CactusGroup.AdjGroup.toOneIndexed (n : ℕ) :
    CactusGroup.AdjGroup n →* CactusOneIndexedGroup n :=
  CactusGroup.AdjGroup.liftSeq (CactusOneIndexedGroup.adjSwitch n)
    (fun _ hi1 hin ↦ CactusOneIndexedGroup.adjSwitch_mul_self hi1 hin)
    (fun _ _ hi1 hij hjn ↦ CactusOneIndexedGroup.adjSwitch_comm_of_lt hi1 hij hjn)
    (fun _ _ _ hi hij hjk hkn ↦
      CactusOneIndexedGroup.adjSwitch_mul_bkIntervalWord_sq hi hij hjk hkn)

@[simp, grind =] lemma CactusGroup.AdjGroup.toOneIndexed_gen (n : ℕ) (i : Fin (n - 1)) :
    CactusGroup.AdjGroup.toOneIndexed n (CactusGroup.AdjGroup.gen i) =
      CactusOneIndexedGroup.adjSwitch n (i.val + 1) :=
  CactusGroup.AdjGroup.liftSeq_gen _ _ _ _ i

lemma CactusGroup.AdjGroup.toOneIndexed_t {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    CactusGroup.AdjGroup.toOneIndexed n (CactusGroup.AdjGroup.t n i) =
      CactusOneIndexedGroup.adjSwitch n i :=
  CactusGroup.AdjGroup.liftSeq_t _ _ _ _ hi1 hin

private lemma cactusOneIndexedToAdj_prefixGen {n r : ℕ} (hrn : r ≤ n) :
    CactusOneIndexedGroup.toAdj n (CactusOneIndexedGroup.prefixGen n r) =
      CactusGroup.bkEvacWord (CactusGroup.AdjGroup.t n) (r - 1) := by
  by_cases hr1 : r ≤ 1
  · have hsub : r - 1 = 0 := by omega
    rw [CactusOneIndexedGroup.prefixGen_of_le_one n hr1, map_one, hsub,
      CactusGroup.bkEvacWord_zero]
  · rw [CactusOneIndexedGroup.prefixGen_of_bounds (by omega) hrn,
      CactusOneIndexedGroup.toAdj_gen, CactusGroup.bkIntervalWord_def]
    have hq2 : CactusGroup.bkEvacWord (CactusGroup.AdjGroup.t n) (r - 1) *
        CactusGroup.bkEvacWord (CactusGroup.AdjGroup.t n) (r - 1) = 1 :=
      CactusGroup.bkEvacWord_mul_self (n := n)
        (fun i _ _ ↦ CactusGroup.AdjGroup.t_mul_self n i)
        (fun _ _ hi hij hjn ↦ CactusGroup.AdjGroup.t_comm_of_lt hi hij hjn)
        (by omega)
    rw [hq2, one_mul]

/-- Chmutov--Glick--Pylyavskyy canonical group isomorphism
`CactusOneIndexedGroup n ≃* CactusGroup.AdjGroup n` ($J_n^{(1)} \simeq J_n^{\mathrm{adj}}$). -/
@[expose] def CactusOneIndexedGroup.equivAdj (n : ℕ) :
    CactusOneIndexedGroup n ≃* CactusGroup.AdjGroup n where
  toFun := CactusOneIndexedGroup.toAdj n
  invFun := CactusGroup.AdjGroup.toOneIndexed n
  left_inv x := DFunLike.congr_fun
    (show (CactusGroup.AdjGroup.toOneIndexed n).comp (CactusOneIndexedGroup.toAdj n) =
        MonoidHom.id _ by
      ext I
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, CactusOneIndexedGroup.toAdj_gen,
        MonoidHom.map_bkIntervalWord]
      have hcongr : CactusGroup.bkIntervalWord
            (fun i ↦ CactusGroup.AdjGroup.toOneIndexed n (CactusGroup.AdjGroup.t n i))
            I.left I.right =
          CactusGroup.bkIntervalWord (CactusOneIndexedGroup.adjSwitch n) I.left I.right :=
        CactusGroup.bkIntervalWord_congr I.one_le_left (fun i hi1 hik ↦
          CactusGroup.AdjGroup.toOneIndexed_t hi1 (lt_of_lt_of_le hik I.right_le))
      rw [hcongr, CactusOneIndexedGroup.bkIntervalWord_adjSwitch I.one_le_left I.lt I.right_le]) x
  right_inv y := DFunLike.congr_fun
    (show (CactusOneIndexedGroup.toAdj n).comp (CactusGroup.AdjGroup.toOneIndexed n) =
        MonoidHom.id _ by
      ext i
      have hi1 : 1 ≤ i.val + 1 := by omega
      have hin : i.val + 1 < n := by have := i.isLt; omega
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
        CactusGroup.AdjGroup.toOneIndexed_gen, CactusOneIndexedGroup.adjSwitch_def, map_mul]
      rw [cactusOneIndexedToAdj_prefixGen (by omega),
        cactusOneIndexedToAdj_prefixGen (by omega),
        cactusOneIndexedToAdj_prefixGen (by omega)]
      have hrec := CactusGroup.bkEvacWord_recover_t (n := n) (t := CactusGroup.AdjGroup.t n)
        (fun k _ _ ↦ CactusGroup.AdjGroup.t_mul_self n k)
        (fun _ _ hk hkj hjn ↦ CactusGroup.AdjGroup.t_comm_of_lt hk hkj hjn) hi1 hin
      have hsub1 : i.val + 1 + 1 - 1 = i.val + 1 := Nat.add_sub_cancel (i.val + 1) 1
      have hsub2 : i.val + 1 - 1 - 1 = i.val + 1 - 2 := by omega
      rw [hsub1, hsub2, hrec, CactusGroup.AdjGroup.t_succ_val]) y
  map_mul' := (CactusOneIndexedGroup.toAdj n).map_mul

@[simp, grind =] lemma CactusOneIndexedGroup.equivAdj_gen (n : ℕ)
    (I : CactusOneIndexedInterval n) :
    CactusOneIndexedGroup.equivAdj n (CactusOneIndexedGroup.gen I) =
      CactusGroup.bkIntervalWord (CactusGroup.AdjGroup.t n) I.left I.right :=
  CactusOneIndexedGroup.toAdj_gen n I

@[simp, grind =] lemma CactusOneIndexedGroup.equivAdj_symm_gen (n : ℕ) (i : Fin (n - 1)) :
    (CactusOneIndexedGroup.equivAdj n).symm (CactusGroup.AdjGroup.gen i) =
      CactusOneIndexedGroup.adjSwitch n (i.val + 1) :=
  CactusGroup.AdjGroup.toOneIndexed_gen n i

/-- Chmutov--Glick--Pylyavskyy canonical group isomorphism
`CactusGroup n ≃* CactusGroup.AdjGroup n` ($J_n \simeq J_n^{\mathrm{adj}}$). -/
@[expose] def CactusGroup.equivAdj (n : ℕ) : CactusGroup n ≃* CactusGroup.AdjGroup n :=
  (cactusOneIndexedMulEquiv n).symm.trans (CactusOneIndexedGroup.equivAdj n)

@[simp, grind =] lemma CactusGroup.equivAdj_gen (n : ℕ) (J : CactusInterval n) :
    CactusGroup.equivAdj n (CactusGroup.gen J) =
      CactusGroup.bkIntervalWord (CactusGroup.AdjGroup.t n) (J.left.val + 1) (J.right.val + 1) :=
  by simp [CactusGroup.equivAdj]

@[simp, grind =] lemma CactusGroup.equivAdj_symm_gen (n : ℕ) (i : Fin (n - 1)) :
    (CactusGroup.equivAdj n).symm (CactusGroup.AdjGroup.gen i) =
      cactusOneIndexedMulEquiv n (CactusOneIndexedGroup.adjSwitch n (i.val + 1)) := by
  simp [CactusGroup.equivAdj]

end MainEquivalences

/-! ### Low-degree structural checks for `CactusGroup.AdjGroup n` -/

namespace CactusGroup.AdjGroup

/-- For $n \le 1$, `CactusGroup.AdjGroup n` is trivial (`Subsingleton`). -/
theorem subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (AdjGroup n) :=
  have : Subsingleton (CactusGroup n) := CactusGroup.subsingleton_of_le_one hn
  (CactusGroup.equivAdj n).symm.injective.subsingleton

/-- `CactusGroup.AdjGroup 0` is trivial. -/
instance instSubsingletonZero : Subsingleton (AdjGroup 0) :=
  subsingleton_of_le_one (by decide)

/-- `CactusGroup.AdjGroup 1` is trivial. -/
instance instSubsingletonOne : Subsingleton (AdjGroup 1) :=
  subsingleton_of_le_one (by decide)

/-- For $n \ge 2$, `CactusGroup.AdjGroup n` is nontrivial. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (AdjGroup n) :=
  have : Nontrivial (CactusGroup n) := CactusGroup.nontrivial_of_two_le hn
  (CactusGroup.equivAdj n).symm.toEquiv.nontrivial

/-- Canonical isomorphism `CactusGroup.AdjGroup 2 ≃* Multiplicative (ZMod 2)`. -/
@[expose] def twoMulEquiv : AdjGroup 2 ≃* Multiplicative (ZMod 2) :=
  (CactusGroup.equivAdj 2).symm.trans CactusGroup.twoMulEquiv

/-- `CactusGroup.AdjGroup 2` has exact cardinality $2$. -/
theorem card_two : Nat.card (AdjGroup 2) = 2 := by
  rw [← Nat.card_congr (CactusGroup.equivAdj 2).toEquiv, CactusGroup.card_two]

/-- For every $n \ge 3$, `CactusGroup.AdjGroup n` is non-abelian. -/
theorem not_isMulCommutative_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsMulCommutative (AdjGroup n) := fun hc ↦ by
  obtain ⟨x, y, hxy⟩ := CactusGroup.not_commute_of_three_le hn
  apply hxy
  apply (CactusGroup.equivAdj n).injective
  rw [map_mul, map_mul]
  exact hc.is_comm.comm _ _

/-- In particular, `CactusGroup.AdjGroup 3` is non-abelian. -/
theorem not_isMulCommutative_three : ¬ IsMulCommutative (AdjGroup 3) :=
  not_isMulCommutative_of_three_le (by decide)

end CactusGroup.AdjGroup

end PaperLib
