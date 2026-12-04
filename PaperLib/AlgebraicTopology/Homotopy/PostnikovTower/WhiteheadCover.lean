module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.CondTriv

/-!
# Whitehead Connective Covers, Postnikov Truncations, Splitting, and Tower Cocycles

This module develops the degreewise, exactness, splitting, idempotence, and functorial tower
cocycle theory of Whitehead $n$-connective covers $W_n(\pi)$ and Postnikov $n$-truncations
$P_n(\pi)$ of $\mathbb{N}$-graded families of additive commutative groups
$\pi = (\pi_k)_{k \in \mathbb{N}}$:
1. Degreewise additive group isomorphisms ($\pi_k \simeq P_n(\pi)_k$ for $k \le n$ and
   $W_n(\pi)_k \simeq \pi_k$ for $k \ge n$) and complementary degreewise vanishing (`Subsingleton`
   and zero homomorphisms in the complementary degree ranges).
2. The complementary short exact sequence
   $0 \to W_{n+1}(\pi)_k \to \pi_k \to P_n(\pi)_k \to 0$ in every degree $k \in \mathbb{N}$
   (expressed via `Function.Exact`, `AddMonoidHom.range` = `AddMonoidHom.ker`, and
   `IsShortExactAddHom`), together with its canonical direct-sum splitting
   $\pi_k \simeq W_{n+1}(\pi)_k \times P_n(\pi)_k$ and factor compatibility laws.
3. Iterated truncation absorption and idempotence ($P_n(P_m(\pi))_k \simeq P_n(\pi)_k$ for
   $n \le m$ and $W_n(W_m(\pi))_k \simeq W_n(\pi)_k$ for $m \le n$) with explicit forward, inverse,
   and inclusion/section compatibility laws, together with cocycle composition, bijectivity, and
   vanishing laws for both Postnikov tower transitions $P_\ell(\pi)_k \to P_m(\pi)_k \to P_n(\pi)_k$
   and Whitehead tower transitions $W_m(\pi)_k \to W_n(\pi)_k \to W_p(\pi)_k$.

## Main declarations

- `PaperLib.AlgebraicTopology.subsingleton_postnikovTrunc_of_gt`,
  `PaperLib.AlgebraicTopology.subsingleton_whiteheadCover_of_lt`: degreewise triviality of
  $P_n(\pi)_k$ for $k > n$ and of $W_n(\pi)_k$ for $k < n$.
- `PaperLib.AlgebraicTopology.postnikovProjEquivOfLe`,
  `PaperLib.AlgebraicTopology.whiteheadInclEquivOfGe`: canonical additive group isomorphisms
  $\pi_k \simeq P_n(\pi)_k$ ($k \le n$) and $W_n(\pi)_k \simeq \pi_k$ ($k \ge n$).
- `PaperLib.AlgebraicTopology.exact_whiteheadIncl_postnikovProj`,
  `PaperLib.AlgebraicTopology.range_whiteheadIncl_eq_ker_postnikovProj`,
  `PaperLib.AlgebraicTopology.isShortExactAddHom_whiteheadIncl_postnikovProj`: exactness,
  subgroup equality $\mathrm{range}(j^{(n+1)}_k) = \ker(p^{(n)}_k)$, and short exactness of
  $W_{n+1}(\pi)_k \to \pi_k \to P_n(\pi)_k$ in every degree $k \in \mathbb{N}$.
- `PaperLib.AlgebraicTopology.whiteheadPostnikovProdEquiv`: canonical direct-sum decomposition
  $\pi_k \simeq W_{n+1}(\pi)_k \times P_n(\pi)_k$ in every degree $k \in \mathbb{N}$.
- `PaperLib.AlgebraicTopology.postnikovTruncIterEquivOfLe`,
  `PaperLib.AlgebraicTopology.postnikovTruncIdempotentEquiv`,
  `PaperLib.AlgebraicTopology.whiteheadCoverIterEquivOfGe`,
  `PaperLib.AlgebraicTopology.whiteheadCoverIdempotentEquiv`: absorption and idempotence of
  iterated Postnikov truncations and Whitehead connective covers.
- `PaperLib.AlgebraicTopology.postnikovTransition_comp_postnikovTransition`,
  `PaperLib.AlgebraicTopology.whiteheadTransition_comp_whiteheadTransition`: cocycle composition
  laws for Postnikov and Whitehead tower transition homomorphisms.
-/

public section

namespace PaperLib.AlgebraicTopology

section DegreewiseProperties

variable (π : ℕ → Type*)

/-- For $k > n$, the Postnikov truncation group $P_n(\pi)_k$ is trivial (`Subsingleton`). -/
theorem subsingleton_postnikovTrunc_of_gt {n k : ℕ} (h : n < k) :
    Subsingleton (PostnikovTrunc π n k) :=
  CondTriv.subsingleton_of_neg (π k) (Nat.not_le.mpr h)

/-- For $k < n$, the Whitehead connective cover group $W_n(\pi)_k$ is trivial (`Subsingleton`). -/
theorem subsingleton_whiteheadCover_of_lt {n k : ℕ} (h : k < n) :
    Subsingleton (WhiteheadCover π n k) :=
  CondTriv.subsingleton_of_neg (π k) (Nat.not_le.mpr h)

variable [∀ k, AddCommGroup (π k)]

/-- For $k \le n$, the canonical Postnikov truncation projection
$p^{(n)}_k : \pi_k \to P_n(\pi)_k$ is bijective. -/
theorem postnikovProj_bijective_of_le {n k : ℕ} (h : k ≤ n) :
    Function.Bijective (postnikovProj π n k) :=
  CondTriv.proj_bijective (π k) h

/-- For $k \le n$, the canonical Postnikov section homomorphism
$s^{(n)}_k : P_n(\pi)_k \to \pi_k$ is bijective. -/
theorem postnikovSection_bijective_of_le {n k : ℕ} (h : k ≤ n) :
    Function.Bijective (postnikovSection π n k) :=
  CondTriv.incl_bijective (π k) h

/-- For $k \le n$, the canonical Postnikov truncation projection $p^{(n)}_k$ defines an additive
group isomorphism $\pi_k \simeq P_n(\pi)_k$. -/
@[expose]
def postnikovProjEquivOfLe {n k : ℕ} (h : k ≤ n) : π k ≃+ PostnikovTrunc π n k :=
  CondTriv.projEquiv (π k) h

/-- Definitional unfolding of `postnikovProjEquivOfLe` in terms of `CondTriv.projEquiv`. -/
lemma postnikovProjEquivOfLe_def {n k : ℕ} (h : k ≤ n) :
    postnikovProjEquivOfLe π h = CondTriv.projEquiv (π k) h :=
  rfl

/-- Forward evaluation of `postnikovProjEquivOfLe` agrees with `postnikovProj`. -/
@[simp, grind =]
lemma postnikovProjEquivOfLe_apply {n k : ℕ} (h : k ≤ n) (x : π k) :
    postnikovProjEquivOfLe π h x = postnikovProj π n k x :=
  CondTriv.projEquiv_apply (π k) h x

/-- Inverse evaluation of `postnikovProjEquivOfLe` agrees with `postnikovSection`. -/
@[simp, grind =]
lemma postnikovProjEquivOfLe_symm_apply {n k : ℕ} (h : k ≤ n) (x : PostnikovTrunc π n k) :
    (postnikovProjEquivOfLe π h).symm x = postnikovSection π n k x :=
  CondTriv.projEquiv_symm_apply (π k) h x

/-- In degrees $k \le n$, `postnikovSection` is left-inverse to `postnikovProj`. -/
@[simp, grind =]
theorem postnikovSection_postnikovProj_of_le {n k : ℕ} (h : k ≤ n) (x : π k) :
    postnikovSection π n k (postnikovProj π n k x) = x :=
  CondTriv.incl_proj_of_pos (π k) h x

/-- In degrees $k \le n$, `postnikovProj` is left-inverse to `postnikovSection`. -/
@[grind =]
theorem postnikovProj_postnikovSection_of_le {n k : ℕ} (h : k ≤ n) (x : PostnikovTrunc π n k) :
    postnikovProj π n k (postnikovSection π n k x) = x :=
  CondTriv.proj_incl_of_pos (π k) h x

/-- In degrees $k \le n$, `postnikovSection` composed with `postnikovProj` is the identity
homomorphism on $\pi_k$. -/
@[simp, grind =]
theorem postnikovSection_comp_postnikovProj_of_le {n k : ℕ} (h : k ≤ n) :
    (postnikovSection π n k).comp (postnikovProj π n k) = AddMonoidHom.id (π k) := by
  ext x
  exact postnikovSection_postnikovProj_of_le π h x

/-- In degrees $k \le n$, `postnikovProj` composed with `postnikovSection` is the identity
homomorphism on $P_n(\pi)_k$. -/
@[grind =]
theorem postnikovProj_comp_postnikovSection_of_le {n k : ℕ} (h : k ≤ n) :
    (postnikovProj π n k).comp (postnikovSection π n k) =
      AddMonoidHom.id (PostnikovTrunc π n k) := by
  ext x
  exact postnikovProj_postnikovSection_of_le π h x

/-- For $k > n$, every element of $P_n(\pi)_k$ is equal to $0$. -/
theorem postnikovTrunc_eq_zero_of_gt {n k : ℕ} (h : n < k) (x : PostnikovTrunc π n k) :
    x = 0 :=
  CondTriv.eq_zero_of_neg (Nat.not_le.mpr h) x

/-- For $k > n$, the Postnikov truncation projection $p^{(n)}_k$ is the zero homomorphism. -/
theorem postnikovProj_eq_zero_of_gt {n k : ℕ} (h : n < k) :
    postnikovProj π n k = 0 :=
  CondTriv.proj_eq_zero_of_neg (π k) (Nat.not_le.mpr h)

/-- For $k > n$, the Postnikov section homomorphism $s^{(n)}_k$ is the zero homomorphism. -/
theorem postnikovSection_eq_zero_of_gt {n k : ℕ} (h : n < k) :
    postnikovSection π n k = 0 :=
  CondTriv.incl_eq_zero_of_neg (π k) (Nat.not_le.mpr h)

/-- For $k \ge n$, the canonical Whitehead cover inclusion $j^{(n)}_k : W_n(\pi)_k \to \pi_k$ is
bijective. -/
theorem whiteheadIncl_bijective_of_ge {n k : ℕ} (h : n ≤ k) :
    Function.Bijective (whiteheadIncl π n k) :=
  CondTriv.incl_bijective (π k) h

/-- For $k \ge n$, the canonical Whitehead retraction $r^{(n)}_k : \pi_k \to W_n(\pi)_k$ is
bijective. -/
theorem whiteheadRetr_bijective_of_ge {n k : ℕ} (h : n ≤ k) :
    Function.Bijective (whiteheadRetr π n k) :=
  CondTriv.proj_bijective (π k) h

/-- For $k \ge n$, the canonical Whitehead cover inclusion $j^{(n)}_k$ defines an additive group
isomorphism $W_n(\pi)_k \simeq \pi_k$. -/
@[expose]
def whiteheadInclEquivOfGe {n k : ℕ} (h : n ≤ k) : WhiteheadCover π n k ≃+ π k :=
  CondTriv.inclEquiv (π k) h

/-- Definitional unfolding of `whiteheadInclEquivOfGe` in terms of `CondTriv.inclEquiv`. -/
lemma whiteheadInclEquivOfGe_def {n k : ℕ} (h : n ≤ k) :
    whiteheadInclEquivOfGe π h = CondTriv.inclEquiv (π k) h :=
  rfl

/-- Forward evaluation of `whiteheadInclEquivOfGe` agrees with `whiteheadIncl`. -/
@[simp, grind =]
lemma whiteheadInclEquivOfGe_apply {n k : ℕ} (h : n ≤ k) (x : WhiteheadCover π n k) :
    whiteheadInclEquivOfGe π h x = whiteheadIncl π n k x :=
  CondTriv.inclEquiv_apply (π k) h x

/-- Inverse evaluation of `whiteheadInclEquivOfGe` agrees with `whiteheadRetr`. -/
@[simp, grind =]
lemma whiteheadInclEquivOfGe_symm_apply {n k : ℕ} (h : n ≤ k) (x : π k) :
    (whiteheadInclEquivOfGe π h).symm x = whiteheadRetr π n k x :=
  CondTriv.inclEquiv_symm_apply (π k) h x

/-- In degrees $k \ge n$, `whiteheadIncl` is left-inverse to `whiteheadRetr`. -/
@[simp, grind =]
theorem whiteheadIncl_whiteheadRetr_of_ge {n k : ℕ} (h : n ≤ k) (x : π k) :
    whiteheadIncl π n k (whiteheadRetr π n k x) = x :=
  CondTriv.incl_proj_of_pos (π k) h x

/-- In degrees $k \ge n$, `whiteheadRetr` is left-inverse to `whiteheadIncl`. -/
@[grind =]
theorem whiteheadRetr_whiteheadIncl_of_ge {n k : ℕ} (h : n ≤ k) (x : WhiteheadCover π n k) :
    whiteheadRetr π n k (whiteheadIncl π n k x) = x :=
  CondTriv.proj_incl_of_pos (π k) h x

/-- In degrees $k \ge n$, `whiteheadIncl` composed with `whiteheadRetr` is the identity
homomorphism on $\pi_k$. -/
@[simp, grind =]
theorem whiteheadIncl_comp_whiteheadRetr_of_ge {n k : ℕ} (h : n ≤ k) :
    (whiteheadIncl π n k).comp (whiteheadRetr π n k) = AddMonoidHom.id (π k) := by
  ext x
  exact whiteheadIncl_whiteheadRetr_of_ge π h x

/-- In degrees $k \ge n$, `whiteheadRetr` composed with `whiteheadIncl` is the identity
homomorphism on $W_n(\pi)_k$. -/
@[grind =]
theorem whiteheadRetr_comp_whiteheadIncl_of_ge {n k : ℕ} (h : n ≤ k) :
    (whiteheadRetr π n k).comp (whiteheadIncl π n k) =
      AddMonoidHom.id (WhiteheadCover π n k) := by
  ext x
  exact whiteheadRetr_whiteheadIncl_of_ge π h x

/-- For $k < n$, every element of $W_n(\pi)_k$ is equal to $0$. -/
theorem whiteheadCover_eq_zero_of_lt {n k : ℕ} (h : k < n) (x : WhiteheadCover π n k) :
    x = 0 :=
  CondTriv.eq_zero_of_neg (Nat.not_le.mpr h) x

/-- For $k < n$, the Whitehead connective cover inclusion $j^{(n)}_k$ is the zero homomorphism. -/
theorem whiteheadIncl_eq_zero_of_lt {n k : ℕ} (h : k < n) :
    whiteheadIncl π n k = 0 :=
  CondTriv.incl_eq_zero_of_neg (π k) (Nat.not_le.mpr h)

/-- For $k < n$, the Whitehead retraction homomorphism $r^{(n)}_k$ is the zero homomorphism. -/
theorem whiteheadRetr_eq_zero_of_lt {n k : ℕ} (h : k < n) :
    whiteheadRetr π n k = 0 :=
  CondTriv.proj_eq_zero_of_neg (π k) (Nat.not_le.mpr h)

end DegreewiseProperties

section ShortExactAndSplitting

variable (π : ℕ → Type*) [∀ k, AddCommGroup (π k)]

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, the Whitehead cover inclusion
$j^{(n)}_k : W_n(\pi)_k \to \pi_k$ is injective. -/
theorem whiteheadIncl_injective (n k : ℕ) :
    Function.Injective (whiteheadIncl π n k) :=
  CondTriv.incl_injective (n ≤ k) (π k)

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, the Postnikov truncation
projection $p^{(n)}_k : \pi_k \to P_n(\pi)_k$ is surjective. -/
theorem postnikovProj_surjective (n k : ℕ) :
    Function.Surjective (postnikovProj π n k) :=
  CondTriv.proj_surjective (k ≤ n) (π k)

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, the Postnikov section
homomorphism $s^{(n)}_k : P_n(\pi)_k \to \pi_k$ is injective. -/
theorem postnikovSection_injective (n k : ℕ) :
    Function.Injective (postnikovSection π n k) :=
  CondTriv.incl_injective (k ≤ n) (π k)

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, the Whitehead retraction
homomorphism $r^{(n)}_k : \pi_k \to W_n(\pi)_k$ is surjective. -/
theorem whiteheadRetr_surjective (n k : ℕ) :
    Function.Surjective (whiteheadRetr π n k) :=
  CondTriv.proj_surjective (n ≤ k) (π k)

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, `postnikovProj` is a retraction
for `postnikovSection`. -/
@[simp, grind =]
theorem postnikovProj_postnikovSection_apply (n k : ℕ) (x : PostnikovTrunc π n k) :
    postnikovProj π n k (postnikovSection π n k x) = x := by
  rcases le_or_gt k n with hkn | hnk
  · exact postnikovProj_postnikovSection_of_le π hkn x
  · rw [postnikovTrunc_eq_zero_of_gt π hnk (postnikovProj π n k _),
      postnikovTrunc_eq_zero_of_gt π hnk x]

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, `postnikovProj` composed with
`postnikovSection` is the identity on $P_n(\pi)_k$. -/
@[simp, grind =]
theorem postnikovProj_comp_postnikovSection (n k : ℕ) :
    (postnikovProj π n k).comp (postnikovSection π n k) =
      AddMonoidHom.id (PostnikovTrunc π n k) := by
  ext x
  exact postnikovProj_postnikovSection_apply π n k x

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, `whiteheadRetr` is a retraction
for `whiteheadIncl`. -/
@[simp, grind =]
theorem whiteheadRetr_whiteheadIncl_apply (n k : ℕ) (x : WhiteheadCover π n k) :
    whiteheadRetr π n k (whiteheadIncl π n k x) = x := by
  rcases le_or_gt n k with hnk | hkn
  · exact whiteheadRetr_whiteheadIncl_of_ge π hnk x
  · rw [whiteheadCover_eq_zero_of_lt π hkn (whiteheadRetr π n k _),
      whiteheadCover_eq_zero_of_lt π hkn x]

/-- In every degree $k \in \mathbb{N}$ and stage $n \in \mathbb{N}$, `whiteheadRetr` composed with
`whiteheadIncl` is the identity on $W_n(\pi)_k$. -/
@[simp, grind =]
theorem whiteheadRetr_comp_whiteheadIncl (n k : ℕ) :
    (whiteheadRetr π n k).comp (whiteheadIncl π n k) =
      AddMonoidHom.id (WhiteheadCover π n k) := by
  ext x
  exact whiteheadRetr_whiteheadIncl_apply π n k x

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the composition
$p^{(n)}_k \circ j^{(n+1)}_k : W_{n+1}(\pi)_k \to P_n(\pi)_k$ is zero. -/
@[simp, grind =]
theorem postnikovProj_comp_whiteheadIncl (n k : ℕ) :
    (postnikovProj π n k).comp (whiteheadIncl π (n + 1) k) = 0 :=
  CondTriv.proj_comp_incl_eq_zero (π k) (by omega)

/-- Pointwise form of `postnikovProj_comp_whiteheadIncl`:
$p^{(n)}_k(j^{(n+1)}_k(x)) = 0$. -/
@[simp, grind =]
lemma postnikovProj_whiteheadIncl_apply (n k : ℕ) (x : WhiteheadCover π (n + 1) k) :
    postnikovProj π n k (whiteheadIncl π (n + 1) k x) = 0 := by
  rw [← AddMonoidHom.comp_apply, postnikovProj_comp_whiteheadIncl, AddMonoidHom.zero_apply]

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the composition
$r^{(n+1)}_k \circ s^{(n)}_k : P_n(\pi)_k \to W_{n+1}(\pi)_k$ is zero. -/
@[simp, grind =]
theorem whiteheadRetr_comp_postnikovSection (n k : ℕ) :
    (whiteheadRetr π (n + 1) k).comp (postnikovSection π n k) = 0 := by
  rcases le_or_gt k n with hkn | hnk
  · rw [whiteheadRetr_eq_zero_of_lt π (Nat.lt_succ_of_le hkn), AddMonoidHom.zero_comp]
  · rw [postnikovSection_eq_zero_of_gt π hnk, AddMonoidHom.comp_zero]

/-- Pointwise form of `whiteheadRetr_comp_postnikovSection`:
$r^{(n+1)}_k(s^{(n)}_k(x)) = 0$. -/
@[simp, grind =]
lemma whiteheadRetr_postnikovSection_apply (n k : ℕ) (x : PostnikovTrunc π n k) :
    whiteheadRetr π (n + 1) k (postnikovSection π n k x) = 0 := by
  rw [← AddMonoidHom.comp_apply, whiteheadRetr_comp_postnikovSection, AddMonoidHom.zero_apply]

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the pair $(j^{(n+1)}_k, p^{(n)}_k)$ is
exact at $\pi_k$ (`Function.Exact`). -/
theorem exact_whiteheadIncl_postnikovProj (n k : ℕ) :
    Function.Exact (whiteheadIncl π (n + 1) k) (postnikovProj π n k) :=
  CondTriv.exact_incl_proj (π k) (by omega)

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the additive range subgroup
$\mathrm{range}(j^{(n+1)}_k)$ equals the kernel subgroup $\ker(p^{(n)}_k)$. -/
theorem range_whiteheadIncl_eq_ker_postnikovProj (n k : ℕ) :
    (whiteheadIncl π (n + 1) k).range = (postnikovProj π n k).ker :=
  CondTriv.range_incl_eq_ker_proj (π k) (by omega)

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the set-theoretic image (`Set.range`) of
$j^{(n+1)}_k$ (`whiteheadIncl`) equals $\{x \in \pi_k \mid p^{(n)}_k(x) = 0\}$. -/
theorem set_range_whiteheadIncl_eq (n k : ℕ) :
    Set.range (whiteheadIncl π (n + 1) k) = {x : π k | postnikovProj π n k x = 0} :=
  CondTriv.set_range_incl_eq (π k) (by omega)

/-- An element $x \in \pi_k$ lies in the image of $j^{(n+1)}_k$ if and only if
$p^{(n)}_k(x) = 0$. -/
theorem mem_range_whiteheadIncl_iff (n k : ℕ) (x : π k) :
    x ∈ Set.range (whiteheadIncl π (n + 1) k) ↔ postnikovProj π n k x = 0 :=
  (exact_whiteheadIncl_postnikovProj π n k x).symm

/-- Complementary short exact sequence at stage $n$: in every degree $k \in \mathbb{N}$, the
sequence $W_{n+1}(\pi)_k \xrightarrow{j^{(n+1)}_k} \pi_k \xrightarrow{p^{(n)}_k} P_n(\pi)_k$ is
short exact (`IsShortExactAddHom`). -/
theorem isShortExactAddHom_whiteheadIncl_postnikovProj (n k : ℕ) :
    IsShortExactAddHom (whiteheadIncl π (n + 1) k) (postnikovProj π n k) :=
  CondTriv.isShortExactAddHom_incl_proj (π k) (by omega)

/-- Canonical degreewise partition of unity on $\pi_k$: for every stage $n \in \mathbb{N}$, degree
$k \in \mathbb{N}$, and element $x \in \pi_k$, the Whitehead $(n+1)$-cover retraction and Postnikov
$n$-truncation projection sum to $x$ via their canonical inclusions into $\pi_k$. -/
@[simp, grind =]
theorem whiteheadIncl_whiteheadRetr_add_postnikovSection_postnikovProj (n k : ℕ) (x : π k) :
    whiteheadIncl π (n + 1) k (whiteheadRetr π (n + 1) k x) +
      postnikovSection π n k (postnikovProj π n k x) = x := by
  rcases le_or_gt k n with hkn | hnk
  · rw [whiteheadIncl_eq_zero_of_lt π (Nat.lt_succ_of_le hkn), AddMonoidHom.zero_apply,
      postnikovSection_postnikovProj_of_le π hkn x, zero_add]
  · rw [whiteheadIncl_whiteheadRetr_of_ge π (Nat.succ_le_of_lt hnk) x,
      postnikovSection_eq_zero_of_gt π hnk, AddMonoidHom.zero_apply, add_zero]

/-- Canonical direct-sum decomposition of $\pi_k$ into its Whitehead $(n+1)$-connective cover
$W_{n+1}(\pi)_k$ and its Postnikov $n$-truncation $P_n(\pi)_k$, witnessing that the short exact
sequence $0 \to W_{n+1}(\pi)_k \to \pi_k \to P_n(\pi)_k \to 0$ splits canonically in every degree
$k \in \mathbb{N}$. -/
@[expose]
def whiteheadPostnikovProdEquiv (n k : ℕ) :
    π k ≃+ WhiteheadCover π (n + 1) k × PostnikovTrunc π n k where
  toFun x := (whiteheadRetr π (n + 1) k x, postnikovProj π n k x)
  invFun wp := whiteheadIncl π (n + 1) k wp.1 + postnikovSection π n k wp.2
  left_inv := whiteheadIncl_whiteheadRetr_add_postnikovSection_postnikovProj π n k
  right_inv := fun ⟨w, p⟩ ↦ by
    ext
    · simp only [map_add, whiteheadRetr_whiteheadIncl_apply, whiteheadRetr_postnikovSection_apply,
        add_zero]
    · simp only [map_add, postnikovProj_whiteheadIncl_apply, postnikovProj_postnikovSection_apply,
        zero_add]
  map_add' x y := by
    ext <;> simp only [Prod.mk_add_mk, map_add]

/-- Definitional unfolding of `whiteheadPostnikovProdEquiv`. -/
lemma whiteheadPostnikovProdEquiv_def (n k : ℕ) :
    whiteheadPostnikovProdEquiv π n k =
      { toFun := fun x ↦ (whiteheadRetr π (n + 1) k x, postnikovProj π n k x)
        invFun := fun wp ↦ whiteheadIncl π (n + 1) k wp.1 + postnikovSection π n k wp.2
        left_inv := whiteheadIncl_whiteheadRetr_add_postnikovSection_postnikovProj π n k
        right_inv := (whiteheadPostnikovProdEquiv π n k).right_inv
        map_add' := (whiteheadPostnikovProdEquiv π n k).map_add' } :=
  rfl

/-- Forward evaluation of `whiteheadPostnikovProdEquiv` pairs `whiteheadRetr` and
`postnikovProj`. -/
@[simp, grind =]
lemma whiteheadPostnikovProdEquiv_apply (n k : ℕ) (x : π k) :
    whiteheadPostnikovProdEquiv π n k x =
      (whiteheadRetr π (n + 1) k x, postnikovProj π n k x) :=
  rfl

/-- Inverse evaluation of `whiteheadPostnikovProdEquiv` sums `whiteheadIncl` and
`postnikovSection`. -/
@[simp, grind =]
lemma whiteheadPostnikovProdEquiv_symm_apply (n k : ℕ)
    (wp : WhiteheadCover π (n + 1) k × PostnikovTrunc π n k) :
    (whiteheadPostnikovProdEquiv π n k).symm wp =
      whiteheadIncl π (n + 1) k wp.1 + postnikovSection π n k wp.2 :=
  rfl

/-- First factor of `whiteheadPostnikovProdEquiv` recovers the Whitehead retraction
$r^{(n+1)}_k(x)$. -/
@[grind =]
lemma fst_whiteheadPostnikovProdEquiv (n k : ℕ) (x : π k) :
    (whiteheadPostnikovProdEquiv π n k x).1 = whiteheadRetr π (n + 1) k x :=
  rfl

/-- Second factor of `whiteheadPostnikovProdEquiv` recovers the Postnikov projection
$p^{(n)}_k(x)$. -/
@[grind =]
lemma snd_whiteheadPostnikovProdEquiv (n k : ℕ) (x : π k) :
    (whiteheadPostnikovProdEquiv π n k x).2 = postnikovProj π n k x :=
  rfl

/-- Applying `whiteheadPostnikovProdEquiv` to the Whitehead inclusion $j^{(n+1)}_k(w)$ embeds $w$
into the first factor $(w, 0)$. -/
@[grind =]
theorem whiteheadPostnikovProdEquiv_whiteheadIncl (n k : ℕ) (w : WhiteheadCover π (n + 1) k) :
    whiteheadPostnikovProdEquiv π n k (whiteheadIncl π (n + 1) k w) = (w, 0) := by
  simp only [whiteheadPostnikovProdEquiv_apply, whiteheadRetr_whiteheadIncl_apply,
    postnikovProj_whiteheadIncl_apply]

/-- Applying `whiteheadPostnikovProdEquiv` to the Postnikov section $s^{(n)}_k(p)$ embeds $p$ into
the second factor $(0, p)$. -/
@[grind =]
theorem whiteheadPostnikovProdEquiv_postnikovSection (n k : ℕ) (p : PostnikovTrunc π n k) :
    whiteheadPostnikovProdEquiv π n k (postnikovSection π n k p) = (0, p) := by
  simp only [whiteheadPostnikovProdEquiv_apply, whiteheadRetr_postnikovSection_apply,
    postnikovProj_postnikovSection_apply]

/-- Composing $r^{(n+1)}_k$ (`whiteheadRetr`) with the inverse of `whiteheadPostnikovProdEquiv`
recovers the first projection. -/
@[grind =]
theorem whiteheadRetr_whiteheadPostnikovProdEquiv_symm (n k : ℕ)
    (wp : WhiteheadCover π (n + 1) k × PostnikovTrunc π n k) :
    whiteheadRetr π (n + 1) k ((whiteheadPostnikovProdEquiv π n k).symm wp) = wp.1 := by
  simp only [whiteheadPostnikovProdEquiv_symm_apply, map_add, whiteheadRetr_whiteheadIncl_apply,
    whiteheadRetr_postnikovSection_apply, add_zero]

/-- Composing $p^{(n)}_k$ (`postnikovProj`) with the inverse of `whiteheadPostnikovProdEquiv`
recovers the second projection. -/
@[grind =]
theorem postnikovProj_whiteheadPostnikovProdEquiv_symm (n k : ℕ)
    (wp : WhiteheadCover π (n + 1) k × PostnikovTrunc π n k) :
    postnikovProj π n k ((whiteheadPostnikovProdEquiv π n k).symm wp) = wp.2 := by
  simp only [whiteheadPostnikovProdEquiv_symm_apply, map_add, postnikovProj_whiteheadIncl_apply,
    postnikovProj_postnikovSection_apply, zero_add]

end ShortExactAndSplitting

section IdempotenceAndTransitions

variable (π : ℕ → Type*) [∀ k, AddCommGroup (π k)]

/-- For $n \le m$, iterating Postnikov truncations $P_n(P_m(\pi))_k$ is canonically isomorphic to
$P_n(\pi)_k$. -/
@[expose]
def postnikovTruncIterEquivOfLe {n m : ℕ} (hnm : n ≤ m) (k : ℕ) :
    PostnikovTrunc (PostnikovTrunc π m) n k ≃+ PostnikovTrunc π n k :=
  CondTriv.iterEquivOfImp (π k) fun hkn ↦ le_trans hkn hnm

/-- Definitional unfolding of `postnikovTruncIterEquivOfLe`. -/
lemma postnikovTruncIterEquivOfLe_def {n m : ℕ} (hnm : n ≤ m) (k : ℕ) :
    postnikovTruncIterEquivOfLe π hnm k =
      CondTriv.iterEquivOfImp (π k) fun hkn ↦ le_trans hkn hnm :=
  rfl

/-- Evaluating `postnikovTruncIterEquivOfLe` on iterated truncation projections gives
$p^{(n)}_k$ (`postnikovProj`). -/
@[grind =]
theorem postnikovTruncIterEquivOfLe_proj_proj {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (x : π k) :
    postnikovTruncIterEquivOfLe π hnm k
      (postnikovProj (PostnikovTrunc π m) n k (postnikovProj π m k x)) =
      postnikovProj π n k x :=
  CondTriv.iterEquivOfImp_proj_proj (π k) (fun hkn ↦ le_trans hkn hnm) x

/-- Evaluating the inverse of `postnikovTruncIterEquivOfLe` on $p^{(n)}_k(x)$ gives the iterated
truncation projection. -/
@[grind =]
theorem postnikovTruncIterEquivOfLe_symm_proj {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (x : π k) :
    (postnikovTruncIterEquivOfLe π hnm k).symm (postnikovProj π n k x) =
      postnikovProj (PostnikovTrunc π m) n k (postnikovProj π m k x) :=
  CondTriv.iterEquivOfImp_symm_proj (π k) (fun hkn ↦ le_trans hkn hnm) x

/-- Evaluating `postnikovTruncIterEquivOfLe` on an arbitrary element $z \in P_n(P_m(\pi))_k$
applies the iterated Postnikov sections followed by $p^{(n)}_k$. -/
@[simp, grind =]
theorem postnikovTruncIterEquivOfLe_apply {n m : ℕ} (hnm : n ≤ m) (k : ℕ)
    (z : PostnikovTrunc (PostnikovTrunc π m) n k) :
    postnikovTruncIterEquivOfLe π hnm k z =
      postnikovProj π n k
        (postnikovSection π m k (postnikovSection (PostnikovTrunc π m) n k z)) := by
  obtain ⟨w, rfl⟩ := postnikovProj_surjective (PostnikovTrunc π m) n k z
  obtain ⟨x, rfl⟩ := postnikovProj_surjective π m k w
  rw [postnikovTruncIterEquivOfLe_proj_proj]
  rcases le_or_gt k n with hkn | hnk
  · rw [postnikovSection_postnikovProj_of_le _ hkn,
      postnikovSection_postnikovProj_of_le _ (le_trans hkn hnm)]
  · rw [postnikovProj_eq_zero_of_gt π hnk, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]

/-- Evaluating the inverse of `postnikovTruncIterEquivOfLe` on an arbitrary element
$y \in P_n(\pi)_k$ applies $s^{(n)}_k$ followed by the iterated projections $p^{(m)}_k$ and
$p^{(n)}_k$. -/
@[simp, grind =]
theorem postnikovTruncIterEquivOfLe_symm_apply {n m : ℕ} (hnm : n ≤ m) (k : ℕ)
    (y : PostnikovTrunc π n k) :
    (postnikovTruncIterEquivOfLe π hnm k).symm y =
      postnikovProj (PostnikovTrunc π m) n k (postnikovProj π m k (postnikovSection π n k y)) := by
  obtain ⟨x, rfl⟩ := postnikovProj_surjective π n k y
  rw [postnikovTruncIterEquivOfLe_symm_proj]
  rcases le_or_gt k n with hkn | hnk
  · rw [postnikovSection_postnikovProj_of_le _ hkn]
  · rw [postnikovProj_eq_zero_of_gt (PostnikovTrunc π m) hnk, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply]

/-- Compatibility of `postnikovTruncIterEquivOfLe` with `postnikovSection`: applying $s^{(n)}_k$
after the absorption equivalence agrees with the composite of the two Postnikov sections. -/
@[grind =]
theorem postnikovSection_postnikovTruncIterEquivOfLe {n m : ℕ} (hnm : n ≤ m) (k : ℕ)
    (z : PostnikovTrunc (PostnikovTrunc π m) n k) :
    postnikovSection π n k (postnikovTruncIterEquivOfLe π hnm k z) =
      postnikovSection π m k (postnikovSection (PostnikovTrunc π m) n k z) := by
  rw [postnikovTruncIterEquivOfLe_apply]
  rcases le_or_gt k n with hkn | hnk
  · rw [postnikovSection_postnikovProj_of_le _ hkn]
  · rw [postnikovSection_eq_zero_of_gt π hnk,
      postnikovSection_eq_zero_of_gt (PostnikovTrunc π m) hnk, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply, map_zero]

/-- Idempotence of Postnikov $n$-truncation: $P_n(P_n(\pi))_k \simeq P_n(\pi)_k$ in every degree
$k \in \mathbb{N}$. -/
@[expose]
def postnikovTruncIdempotentEquiv (n k : ℕ) :
    PostnikovTrunc (PostnikovTrunc π n) n k ≃+ PostnikovTrunc π n k :=
  postnikovTruncIterEquivOfLe π (le_refl n) k

/-- Definitional unfolding of `postnikovTruncIdempotentEquiv`. -/
lemma postnikovTruncIdempotentEquiv_def (n k : ℕ) :
    postnikovTruncIdempotentEquiv π n k = postnikovTruncIterEquivOfLe π (le_refl n) k :=
  rfl

/-- Evaluating `postnikovTruncIdempotentEquiv` on $z \in P_n(P_n(\pi))_k$ applies the outer
Postnikov section $s^{(n)}_k(z)$. -/
@[simp, grind =]
lemma postnikovTruncIdempotentEquiv_apply (n k : ℕ)
    (z : PostnikovTrunc (PostnikovTrunc π n) n k) :
    postnikovTruncIdempotentEquiv π n k z = postnikovSection (PostnikovTrunc π n) n k z := by
  rw [postnikovTruncIdempotentEquiv_def, postnikovTruncIterEquivOfLe_apply,
    postnikovProj_postnikovSection_apply]

/-- Evaluating the inverse of `postnikovTruncIdempotentEquiv` on $y \in P_n(\pi)_k$ applies the
outer Postnikov projection $p^{(n)}_k(y)$. -/
@[simp, grind =]
lemma postnikovTruncIdempotentEquiv_symm_apply (n k : ℕ) (y : PostnikovTrunc π n k) :
    (postnikovTruncIdempotentEquiv π n k).symm y =
      postnikovProj (PostnikovTrunc π n) n k y := by
  rw [postnikovTruncIdempotentEquiv_def, postnikovTruncIterEquivOfLe_symm_apply,
    postnikovProj_postnikovSection_apply]

/-- Evaluating `postnikovTruncIdempotentEquiv` on iterated truncation projections gives
$p^{(n)}_k$ (`postnikovProj`). -/
@[grind =]
theorem postnikovTruncIdempotentEquiv_proj_proj (n k : ℕ) (x : π k) :
    postnikovTruncIdempotentEquiv π n k
      (postnikovProj (PostnikovTrunc π n) n k (postnikovProj π n k x)) =
      postnikovProj π n k x :=
  postnikovTruncIterEquivOfLe_proj_proj π (le_refl n) k x

/-- Evaluating the inverse of `postnikovTruncIdempotentEquiv` on $p^{(n)}_k(x)$ gives the iterated
truncation projection. -/
@[grind =]
theorem postnikovTruncIdempotentEquiv_symm_proj (n k : ℕ) (x : π k) :
    (postnikovTruncIdempotentEquiv π n k).symm (postnikovProj π n k x) =
      postnikovProj (PostnikovTrunc π n) n k (postnikovProj π n k x) :=
  postnikovTruncIterEquivOfLe_symm_proj π (le_refl n) k x

/-- Compatibility of `postnikovTruncIdempotentEquiv` with `postnikovSection`. -/
@[grind =]
theorem postnikovSection_postnikovTruncIdempotentEquiv (n k : ℕ)
    (z : PostnikovTrunc (PostnikovTrunc π n) n k) :
    postnikovSection π n k (postnikovTruncIdempotentEquiv π n k z) =
      postnikovSection π n k (postnikovSection (PostnikovTrunc π n) n k z) :=
  postnikovSection_postnikovTruncIterEquivOfLe π (le_refl n) k z

/-- For $m \le n$, iterating Whitehead connective covers $W_n(W_m(\pi))_k$ is canonically
isomorphic to $W_n(\pi)_k$. -/
@[expose]
def whiteheadCoverIterEquivOfGe {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    WhiteheadCover (WhiteheadCover π m) n k ≃+ WhiteheadCover π n k :=
  CondTriv.iterEquivOfImp (π k) fun hnk ↦ le_trans hmn hnk

/-- Definitional unfolding of `whiteheadCoverIterEquivOfGe`. -/
lemma whiteheadCoverIterEquivOfGe_def {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    whiteheadCoverIterEquivOfGe π hmn k =
      CondTriv.iterEquivOfImp (π k) fun hnk ↦ le_trans hmn hnk :=
  rfl

/-- Evaluating `whiteheadCoverIterEquivOfGe` on iterated Whitehead retractions gives
$r^{(n)}_k$ (`whiteheadRetr`). -/
@[grind =]
theorem whiteheadCoverIterEquivOfGe_retr_retr {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (x : π k) :
    whiteheadCoverIterEquivOfGe π hmn k
      (whiteheadRetr (WhiteheadCover π m) n k (whiteheadRetr π m k x)) =
      whiteheadRetr π n k x :=
  CondTriv.iterEquivOfImp_proj_proj (π k) (fun hnk ↦ le_trans hmn hnk) x

/-- Evaluating the inverse of `whiteheadCoverIterEquivOfGe` on $r^{(n)}_k(x)$ gives the iterated
Whitehead retraction. -/
@[grind =]
theorem whiteheadCoverIterEquivOfGe_symm_retr {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (x : π k) :
    (whiteheadCoverIterEquivOfGe π hmn k).symm (whiteheadRetr π n k x) =
      whiteheadRetr (WhiteheadCover π m) n k (whiteheadRetr π m k x) :=
  CondTriv.iterEquivOfImp_symm_proj (π k) (fun hnk ↦ le_trans hmn hnk) x

/-- Evaluating `whiteheadCoverIterEquivOfGe` on an arbitrary element $z \in W_n(W_m(\pi))_k$
applies the iterated Whitehead inclusions followed by $r^{(n)}_k$. -/
@[simp, grind =]
theorem whiteheadCoverIterEquivOfGe_apply {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (z : WhiteheadCover (WhiteheadCover π m) n k) :
    whiteheadCoverIterEquivOfGe π hmn k z =
      whiteheadRetr π n k (whiteheadIncl π m k (whiteheadIncl (WhiteheadCover π m) n k z)) := by
  obtain ⟨w, rfl⟩ := whiteheadRetr_surjective (WhiteheadCover π m) n k z
  obtain ⟨x, rfl⟩ := whiteheadRetr_surjective π m k w
  rw [whiteheadCoverIterEquivOfGe_retr_retr]
  rcases le_or_gt n k with hnk | hkn
  · rw [whiteheadIncl_whiteheadRetr_of_ge _ hnk,
      whiteheadIncl_whiteheadRetr_of_ge _ (le_trans hmn hnk)]
  · rw [whiteheadRetr_eq_zero_of_lt π hkn, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]

/-- Evaluating the inverse of `whiteheadCoverIterEquivOfGe` on an arbitrary element
$y \in W_n(\pi)_k$ applies $j^{(n)}_k$ followed by the iterated retractions $r^{(m)}_k$ and
$r^{(n)}_k$. -/
@[simp, grind =]
theorem whiteheadCoverIterEquivOfGe_symm_apply {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (y : WhiteheadCover π n k) :
    (whiteheadCoverIterEquivOfGe π hmn k).symm y =
      whiteheadRetr (WhiteheadCover π m) n k (whiteheadRetr π m k (whiteheadIncl π n k y)) := by
  obtain ⟨x, rfl⟩ := whiteheadRetr_surjective π n k y
  rw [whiteheadCoverIterEquivOfGe_symm_retr]
  rcases le_or_gt n k with hnk | hkn
  · rw [whiteheadIncl_whiteheadRetr_of_ge _ hnk]
  · rw [whiteheadRetr_eq_zero_of_lt (WhiteheadCover π m) hkn, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply]

/-- Compatibility of `whiteheadCoverIterEquivOfGe` with `whiteheadIncl`: applying $j^{(n)}_k$ after
the absorption equivalence agrees with the composite of the two Whitehead inclusions. -/
@[grind =]
theorem whiteheadIncl_whiteheadCoverIterEquivOfGe {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (z : WhiteheadCover (WhiteheadCover π m) n k) :
    whiteheadIncl π n k (whiteheadCoverIterEquivOfGe π hmn k z) =
      whiteheadIncl π m k (whiteheadIncl (WhiteheadCover π m) n k z) := by
  rw [whiteheadCoverIterEquivOfGe_apply]
  rcases le_or_gt n k with hnk | hkn
  · rw [whiteheadIncl_whiteheadRetr_of_ge _ hnk]
  · rw [whiteheadIncl_eq_zero_of_lt π hkn,
      whiteheadIncl_eq_zero_of_lt (WhiteheadCover π m) hkn, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply, map_zero]

/-- Idempotence of Whitehead $n$-connective covers: $W_n(W_n(\pi))_k \simeq W_n(\pi)_k$ in every
degree $k \in \mathbb{N}$. -/
@[expose]
def whiteheadCoverIdempotentEquiv (n k : ℕ) :
    WhiteheadCover (WhiteheadCover π n) n k ≃+ WhiteheadCover π n k :=
  whiteheadCoverIterEquivOfGe π (le_refl n) k

/-- Definitional unfolding of `whiteheadCoverIdempotentEquiv`. -/
lemma whiteheadCoverIdempotentEquiv_def (n k : ℕ) :
    whiteheadCoverIdempotentEquiv π n k = whiteheadCoverIterEquivOfGe π (le_refl n) k :=
  rfl

/-- Evaluating `whiteheadCoverIdempotentEquiv` on $z \in W_n(W_n(\pi))_k$ applies the outer
Whitehead inclusion $j^{(n)}_k(z)$. -/
@[simp, grind =]
lemma whiteheadCoverIdempotentEquiv_apply (n k : ℕ)
    (z : WhiteheadCover (WhiteheadCover π n) n k) :
    whiteheadCoverIdempotentEquiv π n k z = whiteheadIncl (WhiteheadCover π n) n k z := by
  rw [whiteheadCoverIdempotentEquiv_def, whiteheadCoverIterEquivOfGe_apply,
    whiteheadRetr_whiteheadIncl_apply]

/-- Evaluating the inverse of `whiteheadCoverIdempotentEquiv` on $y \in W_n(\pi)_k$ applies the
outer Whitehead retraction $r^{(n)}_k(y)$. -/
@[simp, grind =]
lemma whiteheadCoverIdempotentEquiv_symm_apply (n k : ℕ) (y : WhiteheadCover π n k) :
    (whiteheadCoverIdempotentEquiv π n k).symm y =
      whiteheadRetr (WhiteheadCover π n) n k y := by
  rw [whiteheadCoverIdempotentEquiv_def, whiteheadCoverIterEquivOfGe_symm_apply,
    whiteheadRetr_whiteheadIncl_apply]

/-- Evaluating `whiteheadCoverIdempotentEquiv` on iterated Whitehead retractions gives
$r^{(n)}_k$ (`whiteheadRetr`). -/
@[grind =]
theorem whiteheadCoverIdempotentEquiv_retr_retr (n k : ℕ) (x : π k) :
    whiteheadCoverIdempotentEquiv π n k
      (whiteheadRetr (WhiteheadCover π n) n k (whiteheadRetr π n k x)) =
      whiteheadRetr π n k x :=
  whiteheadCoverIterEquivOfGe_retr_retr π (le_refl n) k x

/-- Evaluating the inverse of `whiteheadCoverIdempotentEquiv` on $r^{(n)}_k(x)$ gives the iterated
Whitehead retraction. -/
@[grind =]
theorem whiteheadCoverIdempotentEquiv_symm_retr (n k : ℕ) (x : π k) :
    (whiteheadCoverIdempotentEquiv π n k).symm (whiteheadRetr π n k x) =
      whiteheadRetr (WhiteheadCover π n) n k (whiteheadRetr π n k x) :=
  whiteheadCoverIterEquivOfGe_symm_retr π (le_refl n) k x

/-- Compatibility of `whiteheadCoverIdempotentEquiv` with `whiteheadIncl`. -/
@[grind =]
theorem whiteheadIncl_whiteheadCoverIdempotentEquiv (n k : ℕ)
    (z : WhiteheadCover (WhiteheadCover π n) n k) :
    whiteheadIncl π n k (whiteheadCoverIdempotentEquiv π n k z) =
      whiteheadIncl π n k (whiteheadIncl (WhiteheadCover π n) n k z) :=
  whiteheadIncl_whiteheadCoverIterEquivOfGe π (le_refl n) k z

/-- For $n \le m$, the Postnikov tower transition map $P_m(\pi)_k \to P_n(\pi)_k$ commutes with
the truncation projections from $\pi_k$. -/
@[simp, grind =]
theorem postnikovTransition_comp_postnikovProj {m n : ℕ} (hnm : n ≤ m) (k : ℕ) :
    (postnikovTransition π m n k).comp (postnikovProj π m k) = postnikovProj π n k :=
  CondTriv.step_comp_proj (π k) fun hkn ↦ le_trans hkn hnm

/-- Pointwise form of `postnikovTransition_comp_postnikovProj`: for $n \le m$,
$q^{(m,n)}_k(p^{(m)}_k(x)) = p^{(n)}_k(x)$. -/
@[simp, grind =]
lemma postnikovTransition_postnikovProj_apply {m n : ℕ} (hnm : n ≤ m) (k : ℕ) (x : π k) :
    postnikovTransition π m n k (postnikovProj π m k x) = postnikovProj π n k x :=
  CondTriv.step_proj_apply (π k) (fun hkn ↦ le_trans hkn hnm) x

/-- For $m \le n$, composing the target Postnikov section $s^{(n)}_k$ with
$q^{(m, n)}_k$ (`postnikovTransition`) recovers the source Postnikov section $s^{(m)}_k$. -/
@[simp, grind =]
theorem postnikovSection_comp_postnikovTransition {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    (postnikovSection π n k).comp (postnikovTransition π m n k) = postnikovSection π m k :=
  CondTriv.incl_comp_step (π k) fun hkm ↦ le_trans hkm hmn

/-- Pointwise form of `postnikovSection_comp_postnikovTransition`: for $m \le n$,
$s^{(n)}_k(q^{(m,n)}_k(x)) = s^{(m)}_k(x)$. -/
@[simp, grind =]
lemma postnikovSection_postnikovTransition_apply {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (x : PostnikovTrunc π m k) :
    postnikovSection π n k (postnikovTransition π m n k x) = postnikovSection π m k x :=
  CondTriv.incl_step_apply (π k) (fun hkm ↦ le_trans hkm hmn) x

/-- For all stages $m, n \in \mathbb{N}$ and every degree $k \in \mathbb{N}$, the Postnikov
transition homomorphism $q^{(m, n)}_k$ (`postnikovTransition`) factors as
$p^{(n)}_k \circ s^{(m)}_k$. -/
theorem postnikovTransition_eq_postnikovProj_comp_postnikovSection (m n k : ℕ) :
    postnikovTransition π m n k = (postnikovProj π n k).comp (postnikovSection π m k) := by
  rcases le_total m n with hmn | hnm
  · rw [← postnikovSection_comp_postnikovTransition π hmn k, ← AddMonoidHom.comp_assoc,
      postnikovProj_comp_postnikovSection, AddMonoidHom.id_comp]
  · rw [← postnikovTransition_comp_postnikovProj π hnm k, AddMonoidHom.comp_assoc,
      postnikovProj_comp_postnikovSection, AddMonoidHom.comp_id]

/-- At any stage $n \in \mathbb{N}$ and degree $k \in \mathbb{N}$, the self-transition homomorphism
$q^{(n, n)}_k$ (`postnikovTransition`) is the identity on $P_n(\pi)_k$. -/
@[simp, grind =]
theorem postnikovTransition_self (n k : ℕ) :
    postnikovTransition π n n k = AddMonoidHom.id (PostnikovTrunc π n k) :=
  CondTriv.step_self (k ≤ n) (π k)

/-- Pointwise form of `postnikovTransition_self`: $q^{(n,n)}_k(x) = x$. -/
@[grind =]
lemma postnikovTransition_self_apply (n k : ℕ) (x : PostnikovTrunc π n k) :
    postnikovTransition π n n k x = x := by
  rw [postnikovTransition_self, AddMonoidHom.id_apply]

/-- Cocycle composition law for the Postnikov tower: for $n \le m \le \ell$, the composite of the
transition $P_\ell(\pi)_k \to P_m(\pi)_k$ followed by $P_m(\pi)_k \to P_n(\pi)_k$ equals the
direct transition $P_\ell(\pi)_k \to P_n(\pi)_k$. -/
@[simp, grind =]
theorem postnikovTransition_comp_postnikovTransition {l m n : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (k : ℕ) :
    (postnikovTransition π m n k).comp (postnikovTransition π l m k) =
      postnikovTransition π l n k := by
  ext x
  obtain ⟨y, rfl⟩ := postnikovProj_surjective π l k x
  simp only [AddMonoidHom.comp_apply, postnikovTransition_postnikovProj_apply π hml,
    postnikovTransition_postnikovProj_apply π hnm,
    postnikovTransition_postnikovProj_apply π (le_trans hnm hml)]

/-- Pointwise form of `postnikovTransition_comp_postnikovTransition`. -/
@[simp, grind =]
lemma postnikovTransition_postnikovTransition_apply {l m n : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (k : ℕ) (x : PostnikovTrunc π l k) :
    postnikovTransition π m n k (postnikovTransition π l m k x) =
      postnikovTransition π l n k x := by
  rw [← AddMonoidHom.comp_apply, postnikovTransition_comp_postnikovTransition π hnm hml]

/-- When $k \le m$ and $k \le n$, the Postnikov transition homomorphism
$q^{(m, n)}_k : P_m(\pi)_k \to P_n(\pi)_k$ (`postnikovTransition`) is bijective. -/
theorem postnikovTransition_bijective_of_le {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    Function.Bijective (postnikovTransition π m n k) :=
  CondTriv.step_bijective_of_pos (π k) hkm hkn

/-- When $n < k$, the Postnikov transition homomorphism $q^{(m, n)}_k$ (`postnikovTransition`) is
the zero homomorphism. -/
theorem postnikovTransition_eq_zero_of_gt {m n k : ℕ} (hnk : n < k) :
    postnikovTransition π m n k = 0 :=
  CondTriv.step_eq_zero_of_neg (π k) (Nat.not_le.mpr hnk)

/-- When $m < k$, the Postnikov transition homomorphism $q^{(m, n)}_k$ (`postnikovTransition`) is
the zero homomorphism. -/
theorem postnikovTransition_eq_zero_of_gt_left {m n k : ℕ} (hmk : m < k) :
    postnikovTransition π m n k = 0 :=
  CondTriv.step_eq_zero_of_neg_left (π k) (Nat.not_le.mpr hmk)

/-- For $n \le m$, the Whitehead connective cover transition map $W_m(\pi)_k \to W_n(\pi)_k$
commutes with the canonical inclusions into $\pi_k$. -/
@[simp, grind =]
theorem whiteheadIncl_comp_whiteheadTransition {m n : ℕ} (hnm : n ≤ m) (k : ℕ) :
    (whiteheadIncl π n k).comp (whiteheadTransition π m n k) = whiteheadIncl π m k :=
  CondTriv.incl_comp_step (π k) fun hmk ↦ le_trans hnm hmk

/-- Pointwise form of `whiteheadIncl_comp_whiteheadTransition`: for $n \le m$,
$j^{(n)}_k(w^{(m,n)}_k(x)) = j^{(m)}_k(x)$. -/
@[simp, grind =]
lemma whiteheadIncl_whiteheadTransition_apply {m n : ℕ} (hnm : n ≤ m) (k : ℕ)
    (x : WhiteheadCover π m k) :
    whiteheadIncl π n k (whiteheadTransition π m n k x) = whiteheadIncl π m k x :=
  CondTriv.incl_step_apply (π k) (fun hmk ↦ le_trans hnm hmk) x

/-- For $m \le n$, composing $w^{(m, n)}_k$ (`whiteheadTransition`) with the source Whitehead
retraction $r^{(m)}_k$ recovers the target Whitehead retraction $r^{(n)}_k$. -/
@[simp, grind =]
theorem whiteheadTransition_comp_whiteheadRetr {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    (whiteheadTransition π m n k).comp (whiteheadRetr π m k) = whiteheadRetr π n k :=
  CondTriv.step_comp_proj (π k) fun hnk ↦ le_trans hmn hnk

/-- Pointwise form of `whiteheadTransition_comp_whiteheadRetr`: for $m \le n$,
$w^{(m,n)}_k(r^{(m)}_k(x)) = r^{(n)}_k(x)$. -/
@[simp, grind =]
lemma whiteheadTransition_whiteheadRetr_apply {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (x : π k) :
    whiteheadTransition π m n k (whiteheadRetr π m k x) = whiteheadRetr π n k x :=
  CondTriv.step_proj_apply (π k) (fun hnk ↦ le_trans hmn hnk) x

/-- For all stages $m, n \in \mathbb{N}$ and every degree $k \in \mathbb{N}$, the Whitehead
transition homomorphism $w^{(m, n)}_k$ (`whiteheadTransition`) factors as
$r^{(n)}_k \circ j^{(m)}_k$. -/
theorem whiteheadTransition_eq_whiteheadRetr_comp_whiteheadIncl (m n k : ℕ) :
    whiteheadTransition π m n k = (whiteheadRetr π n k).comp (whiteheadIncl π m k) := by
  rcases le_total m n with hmn | hnm
  · rw [← whiteheadTransition_comp_whiteheadRetr π hmn k, AddMonoidHom.comp_assoc,
      whiteheadRetr_comp_whiteheadIncl, AddMonoidHom.comp_id]
  · rw [← whiteheadIncl_comp_whiteheadTransition π hnm k, ← AddMonoidHom.comp_assoc,
      whiteheadRetr_comp_whiteheadIncl, AddMonoidHom.id_comp]

/-- At any stage $n \in \mathbb{N}$ and degree $k \in \mathbb{N}$, the self-transition homomorphism
$w^{(n, n)}_k$ (`whiteheadTransition`) is the identity on $W_n(\pi)_k$. -/
@[simp, grind =]
theorem whiteheadTransition_self (n k : ℕ) :
    whiteheadTransition π n n k = AddMonoidHom.id (WhiteheadCover π n k) :=
  CondTriv.step_self (n ≤ k) (π k)

/-- Pointwise form of `whiteheadTransition_self`: $w^{(n,n)}_k(x) = x$. -/
@[grind =]
lemma whiteheadTransition_self_apply (n k : ℕ) (x : WhiteheadCover π n k) :
    whiteheadTransition π n n k x = x := by
  rw [whiteheadTransition_self, AddMonoidHom.id_apply]

/-- Cocycle composition law for the Whitehead tower: for $p \le n \le m$, the composite of the
transition $W_m(\pi)_k \to W_n(\pi)_k$ followed by $W_n(\pi)_k \to W_p(\pi)_k$ equals the direct
transition $W_m(\pi)_k \to W_p(\pi)_k$. -/
@[simp, grind =]
theorem whiteheadTransition_comp_whiteheadTransition {m n p : ℕ} (hpn : p ≤ n) (hnm : n ≤ m)
    (k : ℕ) :
    (whiteheadTransition π n p k).comp (whiteheadTransition π m n k) =
      whiteheadTransition π m p k := by
  ext x
  apply whiteheadIncl_injective π p k
  simp only [AddMonoidHom.comp_apply, whiteheadIncl_whiteheadTransition_apply π hpn,
    whiteheadIncl_whiteheadTransition_apply π hnm,
    whiteheadIncl_whiteheadTransition_apply π (le_trans hpn hnm)]

/-- Pointwise form of `whiteheadTransition_comp_whiteheadTransition`. -/
@[simp, grind =]
lemma whiteheadTransition_whiteheadTransition_apply {m n p : ℕ} (hpn : p ≤ n) (hnm : n ≤ m)
    (k : ℕ) (x : WhiteheadCover π m k) :
    whiteheadTransition π n p k (whiteheadTransition π m n k x) =
      whiteheadTransition π m p k x := by
  rw [← AddMonoidHom.comp_apply, whiteheadTransition_comp_whiteheadTransition π hpn hnm]

/-- When $m \le k$ and $n \le k$, the Whitehead transition homomorphism
$w^{(m, n)}_k : W_m(\pi)_k \to W_n(\pi)_k$ (`whiteheadTransition`) is bijective. -/
theorem whiteheadTransition_bijective_of_ge {m n k : ℕ} (hmk : m ≤ k) (hnk : n ≤ k) :
    Function.Bijective (whiteheadTransition π m n k) :=
  CondTriv.step_bijective_of_pos (π k) hmk hnk

/-- When $k < n$, the Whitehead transition homomorphism $w^{(m, n)}_k$ (`whiteheadTransition`) is
the zero homomorphism. -/
theorem whiteheadTransition_eq_zero_of_lt {m n k : ℕ} (hkn : k < n) :
    whiteheadTransition π m n k = 0 :=
  CondTriv.step_eq_zero_of_neg (π k) (Nat.not_le.mpr hkn)

/-- When $k < m$, the Whitehead transition homomorphism $w^{(m, n)}_k$ (`whiteheadTransition`) is
the zero homomorphism. -/
theorem whiteheadTransition_eq_zero_of_lt_left {m n k : ℕ} (hkm : k < m) :
    whiteheadTransition π m n k = 0 :=
  CondTriv.step_eq_zero_of_neg_left (π k) (Nat.not_le.mpr hkm)

end IdempotenceAndTransitions

end PaperLib.AlgebraicTopology
