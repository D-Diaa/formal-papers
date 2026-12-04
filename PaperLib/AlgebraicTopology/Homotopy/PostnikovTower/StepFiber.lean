module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.Basic
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.WhiteheadCover
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover

/-!
# Single-Layer Eilenberg–Mac Lane Step Fibers and Topological Postnikov–Whitehead Realizations

This module establishes the single-layer Eilenberg–Mac Lane structure of Postnikov and Whitehead
tower steps, their topological realizations on Hausdorff pointed spaces via cell-attachment
Postnikov stages and mapping-path $n$-connected covers, and concrete nontriviality and
non-tautology witnesses:
1. Kernel subgroup lattice characterizations ($\ker(q^{(n)}_k) = \bot$ for $k \ne n + 1$ and
   $\ker(q^{(n)}_{n+1}) = \top$ for $k = n + 1$) and identification of the single-layer Postnikov
   step kernel $F^{(n)}_k = \ker(P_{n+1}(\pi)_k \to P_n(\pi)_k)$ as a graded Eilenberg–Mac Lane
   $K(\pi_{n+1}, n+1)$ group family (`IsEilenbergMacLaneGraded`).
2. The single-step Whitehead short exact sequence
   $0 \to W_{n+1}(\pi)_k \to W_n(\pi)_k \to P_n(W_n(\pi))_k \to 0$ in every degree
   $k \in \mathbb{N}$
   and identification of the quotient layer $P_n(W_n(\pi))$ as a graded Eilenberg–Mac Lane
   $K(\pi_n, n)$ group family.
3. Canonical topological realizations for any Hausdorff pointed space $(X, x_0)$ and $n \ge 1$,
   identifying $P_n(\widetilde{\pi}^{\mathrm{ab}}(X, x_0))$ with the reduced abelianized homotopy
   groups of `TauCeti.killHomotopyGroups` at threshold $n + 1$, and identifying the reduced
   abelianized homotopy groups of `TauCeti.nConnectedCover` with
   $W_{n+1}(\widetilde{\pi}^{\mathrm{ab}}(X, x_0))$, compatibly with the induced homotopy group
   homomorphisms.
4. Nontriviality preservation and concrete integer witnesses on general nontrivial graded abelian
   groups and on the constant integer family $k \mapsto \mathbb{Z}$.

## Main declarations

- `PaperLib.AlgebraicTopology.ker_postnikovStep_eq_bot_of_ne`,
  `PaperLib.AlgebraicTopology.ker_postnikovStep_eq_top_succ`,
  `PaperLib.AlgebraicTopology.postnikovStepFiberEquiv`,
  `PaperLib.AlgebraicTopology.isEilenbergMacLaneGraded_postnikovStepFiber`: kernel subgroup lattice
  characterizations and identification of the Postnikov step kernel $F^{(n)}$ as a graded
  $K(\pi_{n+1}, n+1)$ group family.
- `PaperLib.AlgebraicTopology.isShortExactAddHom_whiteheadStep_postnikovProj`,
  `PaperLib.AlgebraicTopology.whiteheadStepLayerEquiv`,
  `PaperLib.AlgebraicTopology.isEilenbergMacLaneGraded_postnikovTrunc_whiteheadCover`: short
  exactness of $W_{n+1}(\pi)_k \to W_n(\pi)_k \to P_n(W_n(\pi))_k$ and identification of
  $P_n(W_n(\pi))$ as a graded $K(\pi_n, n)$ group family.
- `PaperLib.AlgebraicTopology.killHomotopyGroupsPostnikovTruncEquiv`,
  `PaperLib.AlgebraicTopology.killHomotopyGroupsPostnikovTruncEquiv_comp_postnikovProj`,
  `PaperLib.AlgebraicTopology.killHomotopyGroupsPostnikovTruncEquiv_symm_comp_map`,
  `PaperLib.AlgebraicTopology.isGradedBijective_killHomotopyGroupsPostnikovTruncEquiv`,
  `PaperLib.AlgebraicTopology.nConnectedCoverWhiteheadCoverEquiv`,
  `PaperLib.AlgebraicTopology.whiteheadIncl_comp_nConnectedCoverWhiteheadCoverEquiv`,
  `PaperLib.AlgebraicTopology.isGradedBijective_nConnectedCoverWhiteheadCoverEquiv`: degreewise
  uniform topological realization isomorphisms, functorial pushforward compatibilities, and graded
  bijectivity (`IsGradedBijective`) on `TauCeti.killHomotopyGroups` and `TauCeti.nConnectedCover`.
- `PaperLib.AlgebraicTopology.nontrivial_postnikovTrunc_int_of_le`,
  `PaperLib.AlgebraicTopology.nontrivial_whiteheadCover_int_of_ge`,
  `PaperLib.AlgebraicTopology.nontrivial_postnikovStepFiber_int_succ`,
  `PaperLib.AlgebraicTopology.isShortExactAddHom_whiteheadIncl_postnikovProj_int`,
  `PaperLib.AlgebraicTopology.isShortExactAddHom_whiteheadStep_postnikovProj_int`,
  `PaperLib.AlgebraicTopology.not_isShortExactAddHom_id_int`,
  `PaperLib.AlgebraicTopology.isEilenbergMacLaneGraded_postnikovStepFiber_int`,
  `PaperLib.AlgebraicTopology.not_isEilenbergMacLaneGraded_postnikovStepFiber_of_ne`,
  `PaperLib.AlgebraicTopology.not_isEilenbergMacLaneGraded_const_int`: nontriviality preservation
  and concrete non-vacuity and non-tautology witnesses.
-/

public section

namespace PaperLib.AlgebraicTopology

section PostnikovStepFiber

variable (π : ℕ → Type*) [∀ k, AddCommGroup (π k)]

/-- In every degree $k \ne n + 1$, the kernel subgroup $\ker(q^{(n)}_k)$ is the bottom subgroup
$\bot$. -/
theorem ker_postnikovStep_eq_bot_of_ne {n k : ℕ} (h : k ≠ n + 1) :
    (postnikovStep π n k).ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  rcases Nat.lt_or_ge n k with hnk | hkn
  · exact postnikovTrunc_eq_zero_of_gt π (Nat.lt_of_le_of_ne hnk (Ne.symm h)) x
  · exact (postnikovTransition_bijective_of_le π (Nat.le_succ_of_le hkn) hkn).injective
      (hx.trans (map_zero _).symm)

/-- In every degree $k \ne n + 1$, the Postnikov step kernel
$F^{(n)}_k = \ker(P_{n+1}(\pi)_k \to P_n(\pi)_k)$ is trivial (`Subsingleton`). -/
theorem subsingleton_postnikovStepFiber_of_ne {n k : ℕ} (h : k ≠ n + 1) :
    Subsingleton (PostnikovStepFiber π n k) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hx : x.1 = 0 := AddSubgroup.mem_bot.mp (ker_postnikovStep_eq_bot_of_ne π h ▸ x.2)
  have hy : y.1 = 0 := AddSubgroup.mem_bot.mp (ker_postnikovStep_eq_bot_of_ne π h ▸ y.2)
  exact hx.trans hy.symm

/-- In every degree $k \ne n + 1$, every element of the Postnikov step kernel
$F^{(n)}_k = \ker(P_{n+1}(\pi)_k \to P_n(\pi)_k)$ is equal to $0$. -/
theorem postnikovStepFiber_eq_zero_of_ne {n k : ℕ} (h : k ≠ n + 1)
    (x : PostnikovStepFiber π n k) : x = 0 :=
  @Subsingleton.elim _ (subsingleton_postnikovStepFiber_of_ne π h) x 0

/-- In degree $k = n + 1$, the kernel subgroup $\ker(q^{(n)}_{n+1})$ is the top subgroup $\top$. -/
@[simp, grind =]
theorem ker_postnikovStep_eq_top_succ (n : ℕ) :
    (postnikovStep π n (n + 1)).ker = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  rw [AddMonoidHom.mem_ker, postnikovStep_apply,
    postnikovTransition_eq_zero_of_gt π (Nat.lt_succ_self n), AddMonoidHom.zero_apply]

/-- In degree $k = n + 1$, every element of $P_{n+1}(\pi)_{n+1}$ belongs to the kernel subgroup
$\ker(q^{(n)}_{n+1})$. -/
theorem mem_postnikovStep_ker_succ (n : ℕ) (x : PostnikovTrunc π (n + 1) (n + 1)) :
    x ∈ (postnikovStep π n (n + 1)).ker := by
  rw [ker_postnikovStep_eq_top_succ]
  exact AddSubgroup.mem_top x

/-- The canonical additive group isomorphism
$F^{(n)}_{n+1} = \ker(P_{n+1}(\pi)_{n+1} \to P_n(\pi)_{n+1}) \simeq \pi_{n+1}$ in degree
$k = n + 1$. -/
@[expose] def postnikovStepFiberEquiv (n : ℕ) :
    PostnikovStepFiber π n (n + 1) ≃+ π (n + 1) where
  toFun x := postnikovSection π (n + 1) (n + 1) x.1
  invFun y := ⟨postnikovProj π (n + 1) (n + 1) y, mem_postnikovStep_ker_succ π n _⟩
  left_inv x := Subtype.ext (postnikovProj_postnikovSection_of_le π (le_refl (n + 1)) x.1)
  right_inv y := postnikovSection_postnikovProj_of_le π (le_refl (n + 1)) y
  map_add' x y := map_add (postnikovSection π (n + 1) (n + 1)) x.1 y.1

/-- Definitional unfolding of `postnikovStepFiberEquiv`. -/
lemma postnikovStepFiberEquiv_def (n : ℕ) :
    postnikovStepFiberEquiv π n =
      { toFun := fun x ↦ postnikovSection π (n + 1) (n + 1) x.1
        invFun := fun y ↦ ⟨postnikovProj π (n + 1) (n + 1) y, mem_postnikovStep_ker_succ π n _⟩
        left_inv := fun x ↦
          Subtype.ext (postnikovProj_postnikovSection_of_le π (le_refl (n + 1)) x.1)
        right_inv := fun y ↦ postnikovSection_postnikovProj_of_le π (le_refl (n + 1)) y
        map_add' := fun x y ↦ map_add (postnikovSection π (n + 1) (n + 1)) x.1 y.1 } :=
  rfl

/-- Forward evaluation of `postnikovStepFiberEquiv` applies `postnikovSection` to the underlying
element. -/
@[simp, grind =]
lemma postnikovStepFiberEquiv_apply (n : ℕ) (x : PostnikovStepFiber π n (n + 1)) :
    postnikovStepFiberEquiv π n x = postnikovSection π (n + 1) (n + 1) x.1 :=
  rfl

/-- Inverse evaluation of `postnikovStepFiberEquiv` embeds $y$ via `postnikovProj` in degree
$n + 1$. -/
@[simp, grind =]
lemma postnikovStepFiberEquiv_symm_apply (n : ℕ) (y : π (n + 1)) :
    (postnikovStepFiberEquiv π n).symm y =
      ⟨postnikovProj π (n + 1) (n + 1) y,
        mem_postnikovStep_ker_succ π n (postnikovProj π (n + 1) (n + 1) y)⟩ :=
  rfl

/-- Evaluating the underlying element of the inverse of `postnikovStepFiberEquiv` on
$y \in \pi_{n+1}$ embeds $y$ via `postnikovProj` in degree $n + 1$. -/
@[grind =]
theorem postnikovStepFiberEquiv_symm_coe (n : ℕ) (y : π (n + 1)) :
    ((postnikovStepFiberEquiv π n).symm y : PostnikovTrunc π (n + 1) (n + 1)) =
      postnikovProj π (n + 1) (n + 1) y :=
  rfl

/-- Applying `postnikovProj` in degree $n + 1$ to `postnikovStepFiberEquiv` applied to $x$ recovers
the underlying element of $x$ in $P_{n+1}(\pi)_{n+1}$. -/
@[grind =]
theorem postnikovProj_postnikovStepFiberEquiv_apply (n : ℕ)
    (x : PostnikovStepFiber π n (n + 1)) :
    postnikovProj π (n + 1) (n + 1) (postnikovStepFiberEquiv π n x) = x.1 := by
  rw [postnikovStepFiberEquiv_apply, postnikovProj_postnikovSection_apply]

/-- Single-layer kernel of the Postnikov step $P_{n+1}(\pi) \to P_n(\pi)$ is a graded
$K(\pi_{n+1}, n+1)$ group family: for every $\mathbb{N}$-graded family of additive commutative
groups $\pi$ and every $n \in \mathbb{N}$, `PostnikovStepFiber` equipped with the inverse and
forward homomorphisms of `postnikovStepFiberEquiv` satisfies `IsEilenbergMacLaneGraded`. -/
theorem isEilenbergMacLaneGraded_postnikovStepFiber (n : ℕ) :
    IsEilenbergMacLaneGraded (π (n + 1)) (n + 1) (PostnikovStepFiber π n)
      (postnikovStepFiberEquiv π n).symm.toAddMonoidHom
      (postnikovStepFiberEquiv π n).toAddMonoidHom := by
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g
    exact (postnikovStepFiberEquiv π n).apply_symm_apply g
  · intro x
    exact (postnikovStepFiberEquiv π n).symm_apply_apply x
  · intro k hk x
    exact postnikovStepFiber_eq_zero_of_ne π hk x

end PostnikovStepFiber

section WhiteheadStepExactness

variable (π : ℕ → Type*) [∀ k, AddCommGroup (π k)]

/-- Composing the Whitehead cover inclusion $j^{(n)}_k$ with the single-step Whitehead transition
$w^{(n)}_k : W_{n+1}(\pi)_k \to W_n(\pi)_k$ recovers the $(n+1)$-connective inclusion
$j^{(n+1)}_k$. -/
@[grind =]
theorem whiteheadIncl_comp_whiteheadStep (n k : ℕ) :
    (whiteheadIncl π n k).comp (whiteheadStep π n k) = whiteheadIncl π (n + 1) k :=
  whiteheadIncl_comp_whiteheadTransition π (Nat.le_succ n) k

/-- Pointwise form of `whiteheadIncl_comp_whiteheadStep`:
$j^{(n)}_k(w^{(n)}_k(x)) = j^{(n+1)}_k(x)$. -/
@[grind =]
lemma whiteheadIncl_whiteheadStep_apply (n k : ℕ) (x : WhiteheadCover π (n + 1) k) :
    whiteheadIncl π n k (whiteheadStep π n k x) = whiteheadIncl π (n + 1) k x :=
  whiteheadIncl_whiteheadTransition_apply π (Nat.le_succ n) k x

/-- Pointwise form of `whiteheadStep_comp_whiteheadCoverIterEquivOfGe`. -/
@[grind =]
lemma whiteheadStep_whiteheadCoverIterEquivOfGe_apply (n k : ℕ)
    (z : WhiteheadCover (WhiteheadCover π n) (n + 1) k) :
    whiteheadStep π n k (whiteheadCoverIterEquivOfGe π (Nat.le_succ n) k z) =
      whiteheadIncl (WhiteheadCover π n) (n + 1) k z := by
  apply whiteheadIncl_injective π n k
  rw [whiteheadIncl_whiteheadStep_apply,
    whiteheadIncl_whiteheadCoverIterEquivOfGe π (Nat.le_succ n) k z]

/-- Under the iterated Whitehead absorption isomorphism
$W_{n+1}(W_n(\pi))_k \simeq W_{n+1}(\pi)_k$, the single-step Whitehead transition $w^{(n)}_k$
corresponds to the canonical inclusion $W_{n+1}(W_n(\pi))_k \to W_n(\pi)_k$. -/
@[grind =]
theorem whiteheadStep_comp_whiteheadCoverIterEquivOfGe (n k : ℕ) :
    (whiteheadStep π n k).comp
      (whiteheadCoverIterEquivOfGe π (Nat.le_succ n) k).toAddMonoidHom =
      whiteheadIncl (WhiteheadCover π n) (n + 1) k := by
  ext z
  exact whiteheadStep_whiteheadCoverIterEquivOfGe_apply π n k z

/-- In every stage $n \in \mathbb{N}$ and degree $k \in \mathbb{N}$, the single-step Whitehead
transition $w^{(n)}_k : W_{n+1}(\pi)_k \to W_n(\pi)_k$ is injective. -/
theorem whiteheadStep_injective (n k : ℕ) :
    Function.Injective (whiteheadStep π n k) := by
  intro x y hxy
  apply whiteheadIncl_injective π (n + 1) k
  rw [← whiteheadIncl_whiteheadStep_apply π n k x,
    ← whiteheadIncl_whiteheadStep_apply π n k y, hxy]

/-- In every stage $n \in \mathbb{N}$ and degree $k \in \mathbb{N}$, the kernel subgroup
$\ker(w^{(n)}_k)$ is the bottom subgroup $\bot$. -/
@[grind =]
theorem ker_whiteheadStep_eq_bot (n k : ℕ) :
    (whiteheadStep π n k).ker = ⊥ :=
  (AddMonoidHom.ker_eq_bot_iff (whiteheadStep π n k)).mpr (whiteheadStep_injective π n k)

/-- In every degree $k \ne n$, the single-step Whitehead transition
$w^{(n)}_k : W_{n+1}(\pi)_k \to W_n(\pi)_k$ is bijective. -/
theorem whiteheadStep_bijective_of_ne {n k : ℕ} (h : k ≠ n) :
    Function.Bijective (whiteheadStep π n k) := by
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · refine ⟨whiteheadStep_injective π n k, fun y ↦ ⟨0, ?_⟩⟩
    rw [map_zero]
    exact (whiteheadCover_eq_zero_of_lt π hkn y).symm
  · exact absurd rfl h
  · exact whiteheadTransition_bijective_of_ge π (Nat.succ_le_of_lt hnk) (Nat.le_of_lt hnk)

/-- In every degree $k \ne n$, the additive range subgroup $\mathrm{range}(w^{(n)}_k)$ is the top
subgroup $\top$. -/
theorem range_whiteheadStep_eq_top_of_ne {n k : ℕ} (h : k ≠ n) :
    (whiteheadStep π n k).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr (whiteheadStep_bijective_of_ne π h).surjective

/-- In degree $k = n$, the single-step Whitehead transition
$w^{(n)}_n : W_{n+1}(\pi)_n \to W_n(\pi)_n$ is the zero homomorphism. -/
@[grind =]
theorem whiteheadStep_eq_zero_self (n : ℕ) :
    whiteheadStep π n n = 0 :=
  whiteheadTransition_eq_zero_of_lt_left π (Nat.lt_succ_self n)

/-- In degree $k = n$, the additive range subgroup $\mathrm{range}(w^{(n)}_n)$ is the bottom
subgroup $\bot$. -/
@[grind =]
theorem range_whiteheadStep_eq_bot_self (n : ℕ) :
    (whiteheadStep π n n).range = ⊥ := by
  rw [whiteheadStep_eq_zero_self, AddMonoidHom.range_zero]

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the pair
$(w^{(n)}_k, p^{(n)}_{W_n(\pi), k})$ is exact at $W_n(\pi)_k$. -/
theorem exact_whiteheadStep_postnikovProj (n k : ℕ) :
    Function.Exact (whiteheadStep π n k) (postnikovProj (WhiteheadCover π n) n k) := by
  intro y
  rw [exact_whiteheadIncl_postnikovProj (WhiteheadCover π n) n k y]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨whiteheadCoverIterEquivOfGe π (Nat.le_succ n) k z,
      whiteheadStep_whiteheadCoverIterEquivOfGe_apply π n k z⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(whiteheadCoverIterEquivOfGe π (Nat.le_succ n) k).symm x, ?_⟩
    rw [← whiteheadStep_whiteheadCoverIterEquivOfGe_apply π n k,
      AddEquiv.apply_symm_apply]

/-- At stage $n$ and in every degree $k \in \mathbb{N}$, the additive range subgroup
$\mathrm{range}(w^{(n)}_k)$ equals $\ker(p^{(n)}_{W_n(\pi), k})$. -/
theorem range_whiteheadStep_eq_ker_postnikovProj (n k : ℕ) :
    (whiteheadStep π n k).range = (postnikovProj (WhiteheadCover π n) n k).ker :=
  SetLike.ext fun y ↦ (exact_whiteheadStep_postnikovProj π n k y).symm

/-- Single-step Whitehead exact sequence at stage $n$: in every degree $k \in \mathbb{N}$, the
sequence
$W_{n+1}(\pi)_k \xrightarrow{w^{(n)}_k} W_n(\pi)_k \xrightarrow{p^{(n)}_k} P_n(W_n(\pi))_k$ is
short exact (`IsShortExactAddHom`). -/
theorem isShortExactAddHom_whiteheadStep_postnikovProj (n k : ℕ) :
    IsShortExactAddHom (whiteheadStep π n k) (postnikovProj (WhiteheadCover π n) n k) :=
  ⟨whiteheadStep_injective π n k,
    postnikovProj_surjective (WhiteheadCover π n) n k,
    exact_whiteheadStep_postnikovProj π n k⟩

/-- In every degree $k \ne n$, every element of the single-step Whitehead quotient group
$P_n(W_n(\pi))_k$ is equal to $0$. -/
theorem postnikovTrunc_whiteheadCover_eq_zero_of_ne {n k : ℕ} (h : k ≠ n)
    (x : PostnikovTrunc (WhiteheadCover π n) n k) : x = 0 := by
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · obtain ⟨y, rfl⟩ := postnikovProj_surjective (WhiteheadCover π n) n k x
    rw [whiteheadCover_eq_zero_of_lt π hkn y, map_zero]
  · exact absurd rfl h
  · exact postnikovTrunc_eq_zero_of_gt (WhiteheadCover π n) hnk x

/-- In every degree $k \ne n$, the single-step Whitehead quotient group $P_n(W_n(\pi))_k$ is
trivial (`Subsingleton`). -/
theorem subsingleton_postnikovTrunc_whiteheadCover_of_ne {n k : ℕ} (h : k ≠ n) :
    Subsingleton (PostnikovTrunc (WhiteheadCover π n) n k) :=
  ⟨fun x y ↦ (postnikovTrunc_whiteheadCover_eq_zero_of_ne π h x).trans
    (postnikovTrunc_whiteheadCover_eq_zero_of_ne π h y).symm⟩

/-- The canonical additive group isomorphism $P_n(W_n(\pi))_n \simeq \pi_n$ in degree $k = n$
identifying the single-step Whitehead quotient group in degree $n$ with $\pi_n$. -/
@[expose] def whiteheadStepLayerEquiv (n : ℕ) :
    PostnikovTrunc (WhiteheadCover π n) n n ≃+ π n :=
  (postnikovProjEquivOfLe (WhiteheadCover π n) (le_refl n)).symm.trans
    (whiteheadInclEquivOfGe π (le_refl n))

/-- Definitional unfolding of `whiteheadStepLayerEquiv`. -/
lemma whiteheadStepLayerEquiv_def (n : ℕ) :
    whiteheadStepLayerEquiv π n =
      (postnikovProjEquivOfLe (WhiteheadCover π n) (le_refl n)).symm.trans
        (whiteheadInclEquivOfGe π (le_refl n)) :=
  rfl

/-- Forward evaluation of `whiteheadStepLayerEquiv` applies `postnikovSection` then
`whiteheadIncl`. -/
@[simp, grind =]
lemma whiteheadStepLayerEquiv_apply (n : ℕ)
    (x : PostnikovTrunc (WhiteheadCover π n) n n) :
    whiteheadStepLayerEquiv π n x =
      whiteheadIncl π n n (postnikovSection (WhiteheadCover π n) n n x) := by
  rw [whiteheadStepLayerEquiv_def, AddEquiv.trans_apply, postnikovProjEquivOfLe_symm_apply,
    whiteheadInclEquivOfGe_apply]

/-- Inverse evaluation of `whiteheadStepLayerEquiv` applies `whiteheadRetr` then
`postnikovProj`. -/
@[simp, grind =]
lemma whiteheadStepLayerEquiv_symm_apply (n : ℕ) (g : π n) :
    (whiteheadStepLayerEquiv π n).symm g =
      postnikovProj (WhiteheadCover π n) n n (whiteheadRetr π n n g) := by
  rw [whiteheadStepLayerEquiv_def, AddEquiv.symm_trans_apply, whiteheadInclEquivOfGe_symm_apply,
    AddEquiv.symm_symm, postnikovProjEquivOfLe_apply]

/-- Single-step quotient layer of the Whitehead tower is a graded $K(\pi_n, n)$ group family: for
every $\mathbb{N}$-graded family of additive commutative groups $\pi$ and every $n \in \mathbb{N}$,
the graded group family $P_n(W_n(\pi))$ equipped with the inverse and forward homomorphisms of
`whiteheadStepLayerEquiv` satisfies `IsEilenbergMacLaneGraded`. -/
theorem isEilenbergMacLaneGraded_postnikovTrunc_whiteheadCover (n : ℕ) :
    IsEilenbergMacLaneGraded (π n) n (PostnikovTrunc (WhiteheadCover π n) n)
      (whiteheadStepLayerEquiv π n).symm.toAddMonoidHom
      (whiteheadStepLayerEquiv π n).toAddMonoidHom := by
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g
    exact (whiteheadStepLayerEquiv π n).apply_symm_apply g
  · intro x
    exact (whiteheadStepLayerEquiv π n).symm_apply_apply x
  · intro k hk x
    exact postnikovTrunc_whiteheadCover_eq_zero_of_ne π hk x

end WhiteheadStepExactness

section TopologicalRealization

/- Explicit universe `u` aligns `TopCat.{u}` and `ReducedAbelianizedHomotopyGroup` in `Type u`. -/
universe u

open scoped Topology Topology.Homotopy

private lemma bijective_monoidHom_toAdditive {M N : Type u} [MulOneClass M] [MulOneClass N]
    {f : M →* N} (hf : Function.Bijective f) :
    Function.Bijective (MonoidHom.toAdditive f) := by
  have hcoe : ⇑(MonoidHom.toAdditive f) = Additive.ofMul ∘ f ∘ Additive.toMul :=
    funext fun x ↦ MonoidHom.toAdditive_apply_apply f x
  rw [hcoe]
  exact Additive.ofMul.bijective.comp (hf.comp Additive.toMul.bijective)

/-- For any pointed Hausdorff space $(X, x_0)$, stage $n \in \mathbb{N}$, and degree $k \le n$,
the homomorphism on `ReducedAbelianizedHomotopyGroup` induced by
`TauCeti.killHomotopyGroupsIncl` at threshold $n + 1$ is bijective. -/
theorem bijective_reducedAbelianizedHomotopyGroup_map_killHomotopyGroupsIncl_of_le
    (n : ℕ) (X : TopCat.{u}) [T2Space X] (x₀ : X) {k : ℕ} (hk : k ≤ n) :
    Function.Bijective
      (ReducedAbelianizedHomotopyGroup.map (x₀ := x₀)
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k) := by
  match k with
  | 0 => exact Function.bijective_of_subsingleton' _
  | 1 =>
    have hcong :
        (TauCeti.killHomotopyGroupsHomotopyGroupMulEquiv (n + 1) X x₀ 1
          (Nat.lt_succ_of_le hk)).abelianizationCongr.toMonoidHom =
          Group.Abelianization.map
            (HomotopyGroup.mapHom (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl) := by
      ext a
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Group.abelianizationCongr_of,
        TauCeti.killHomotopyGroupsHomotopyGroupMulEquiv_apply, Group.Abelianization.map_of,
        HomotopyGroup.mapHom_apply]
    have hbij : Function.Bijective
        (Group.Abelianization.map
          (HomotopyGroup.mapHom (N := Fin 1)
            (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl)) :=
      congrArg (fun f : Group.Abelianization (π_ 1 X x₀) →* _ ↦ Function.Bijective f) hcong ▸
        MulEquiv.bijective _
    rw [ReducedAbelianizedHomotopyGroup.map_one, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
    exact (AddEquiv.bijective _).comp
      ((bijective_monoidHom_toAdditive hbij).comp (AddEquiv.bijective _))
  | r + 2 =>
    have hbij : Function.Bijective
        (HomotopyGroup.mapHom (N := Fin (r + 2))
          (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl) :=
      TauCeti.bijective_homotopyGroupMap_killHomotopyGroupsIncl (n + 1) X x₀
        ((Nat.card_fin (r + 2)).symm ▸ Nat.lt_succ_of_le hk)
    rw [ReducedAbelianizedHomotopyGroup.map_add_two, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_comp]
    exact (AddEquiv.bijective _).comp
      ((bijective_monoidHom_toAdditive hbij).comp (AddEquiv.bijective _))

/-- For any pointed Hausdorff space $(X, x_0)$, stage $n \ge 1$, and degree $k > n$, the reduced
abelianized homotopy group of the topological Postnikov $n$-stage `TauCeti.killHomotopyGroups` at
threshold $n + 1$ is a `Subsingleton`. -/
theorem subsingleton_reducedAbelianizedHomotopyGroup_killHomotopyGroups_of_gt
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) {k : ℕ} (hk : n < k) :
    Subsingleton
      (ReducedAbelianizedHomotopyGroup (TauCeti.killHomotopyGroups (n + 1) X x₀)
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀ x₀) k) := by
  match k with
  | 0 => exact False.elim (Nat.not_lt_zero n hk)
  | 1 => exact False.elim (Nat.not_lt.mpr NeZero.one_le hk)
  | r + 2 =>
    have : Subsingleton (π_ (r + 2) (TauCeti.killHomotopyGroups (n + 1) X x₀)
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀ x₀)) :=
      TauCeti.subsingleton_homotopyGroup_killHomotopyGroups (n + 1) X x₀ (Nat.succ_le_of_lt hk)
    exact ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv _ _ r).injective.comp
      Multiplicative.ofAdd.injective).subsingleton

/-- In every degree $k \in \mathbb{N}$, composing the functorial pushforward along
`TauCeti.killHomotopyGroupsIncl` with `postnikovSection` is bijective. -/
theorem bijective_map_killHomotopyGroupsIncl_comp_postnikovSection
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    Function.Bijective
      ((ReducedAbelianizedHomotopyGroup.map
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k).comp
        (postnikovSection (ReducedAbelianizedHomotopyGroup X x₀) n k)) := by
  rcases le_or_gt k n with hkn | hnk
  · exact (bijective_reducedAbelianizedHomotopyGroup_map_killHomotopyGroupsIncl_of_le
        n X x₀ hkn).comp
      (postnikovSection_bijective_of_le (ReducedAbelianizedHomotopyGroup X x₀) hkn)
  · have := subsingleton_postnikovTrunc_of_gt (ReducedAbelianizedHomotopyGroup X x₀) hnk
    have := subsingleton_reducedAbelianizedHomotopyGroup_killHomotopyGroups_of_gt n X x₀ hnk
    exact Function.bijective_of_subsingleton' _

/-- Canonical graded additive group isomorphism identifying the algebraic Postnikov $n$-truncation
$P_n(\widetilde{\pi}^{\mathrm{ab}}(X, x_0))$ with the reduced abelianized homotopy groups of the
topological Postnikov $n$-stage `TauCeti.killHomotopyGroups` at threshold $n + 1$ for any pointed
Hausdorff space $(X, x_0)$ and $n \ge 1$. -/
@[expose] noncomputable def killHomotopyGroupsPostnikovTruncEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    PostnikovTrunc (ReducedAbelianizedHomotopyGroup X x₀) n k ≃+
      ReducedAbelianizedHomotopyGroup (TauCeti.killHomotopyGroups (n + 1) X x₀)
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀ x₀) k :=
  AddEquiv.ofBijective
    ((ReducedAbelianizedHomotopyGroup.map
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k).comp
      (postnikovSection (ReducedAbelianizedHomotopyGroup X x₀) n k))
    (bijective_map_killHomotopyGroupsIncl_comp_postnikovSection n X x₀ k)

/-- Definitional unfolding of `killHomotopyGroupsPostnikovTruncEquiv` via
`AddEquiv.ofBijective`. -/
lemma killHomotopyGroupsPostnikovTruncEquiv_def
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    killHomotopyGroupsPostnikovTruncEquiv n X x₀ k =
      AddEquiv.ofBijective
        ((ReducedAbelianizedHomotopyGroup.map
          (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k).comp
          (postnikovSection (ReducedAbelianizedHomotopyGroup X x₀) n k))
        (bijective_map_killHomotopyGroupsIncl_comp_postnikovSection n X x₀ k) :=
  rfl

/-- Evaluating `killHomotopyGroupsPostnikovTruncEquiv` in any degree $k \in \mathbb{N}$ applies
the Postnikov section $s^{(n)}_k$ followed by the functorial pushforward along
`TauCeti.killHomotopyGroupsIncl`. -/
@[simp, grind =]
lemma killHomotopyGroupsPostnikovTruncEquiv_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (z : PostnikovTrunc (ReducedAbelianizedHomotopyGroup X x₀) n k) :
    killHomotopyGroupsPostnikovTruncEquiv n X x₀ k z =
      ReducedAbelianizedHomotopyGroup.map
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k
        (postnikovSection (ReducedAbelianizedHomotopyGroup X x₀) n k z) :=
  rfl

/-- As an additive homomorphism in every degree $k \in \mathbb{N}$,
`killHomotopyGroupsPostnikovTruncEquiv` factors as the pushforward along
`TauCeti.killHomotopyGroupsIncl` composed with `postnikovSection`
($\Theta^{(n)}_k = \widetilde{\pi}^{\mathrm{ab}}(j)_k \circ s^{(n)}_k$). -/
theorem toAddMonoidHom_killHomotopyGroupsPostnikovTruncEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    (killHomotopyGroupsPostnikovTruncEquiv n X x₀ k).toAddMonoidHom =
      (ReducedAbelianizedHomotopyGroup.map
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k).comp
        (postnikovSection (ReducedAbelianizedHomotopyGroup X x₀) n k) :=
  AddMonoidHom.ext (killHomotopyGroupsPostnikovTruncEquiv_apply n X x₀ k)

/-- Pointwise compatibility of `killHomotopyGroupsPostnikovTruncEquiv` with `postnikovProj` in
every degree $k \in \mathbb{N}$:
$\Theta^{(n)}_k(p^{(n)}_k(x)) = \widetilde{\pi}^{\mathrm{ab}}(j)_k(x)$. -/
@[grind =]
theorem killHomotopyGroupsPostnikovTruncEquiv_postnikovProj_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (x : ReducedAbelianizedHomotopyGroup X x₀ k) :
    killHomotopyGroupsPostnikovTruncEquiv n X x₀ k
        (postnikovProj (ReducedAbelianizedHomotopyGroup X x₀) n k x) =
      ReducedAbelianizedHomotopyGroup.map
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k x := by
  rcases le_or_gt k n with hkn | hnk
  · rw [killHomotopyGroupsPostnikovTruncEquiv_apply,
      postnikovSection_postnikovProj_of_le _ hkn]
  · have := subsingleton_reducedAbelianizedHomotopyGroup_killHomotopyGroups_of_gt n X x₀ hnk
    exact Subsingleton.elim _ _

/-- In every degree $k \in \mathbb{N}$, composing `killHomotopyGroupsPostnikovTruncEquiv` with
`postnikovProj` equals the functorial pushforward on `ReducedAbelianizedHomotopyGroup` along
`TauCeti.killHomotopyGroupsIncl`
($\Theta^{(n)}_k \circ p^{(n)}_k = \widetilde{\pi}^{\mathrm{ab}}(j)_k$). -/
@[simp, grind =]
theorem killHomotopyGroupsPostnikovTruncEquiv_comp_postnikovProj
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    (killHomotopyGroupsPostnikovTruncEquiv n X x₀ k :
        PostnikovTrunc (ReducedAbelianizedHomotopyGroup X x₀) n k →+
          ReducedAbelianizedHomotopyGroup (TauCeti.killHomotopyGroups (n + 1) X x₀)
            (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀ x₀) k).comp
        (postnikovProj (ReducedAbelianizedHomotopyGroup X x₀) n k) =
      ReducedAbelianizedHomotopyGroup.map
        (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k :=
  AddMonoidHom.ext (killHomotopyGroupsPostnikovTruncEquiv_postnikovProj_apply n X x₀ k)

/-- Pointwise inverse compatibility in every degree $k \in \mathbb{N}$: applying the inverse of
`killHomotopyGroupsPostnikovTruncEquiv` to the pushforward along `TauCeti.killHomotopyGroupsIncl`
recovers `postnikovProj`
($(\Theta^{(n)}_k)^{-1}(\widetilde{\pi}^{\mathrm{ab}}(j)_k(x)) = p^{(n)}_k(x)$). -/
@[simp, grind =]
theorem killHomotopyGroupsPostnikovTruncEquiv_symm_map_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (x : ReducedAbelianizedHomotopyGroup X x₀ k) :
    (killHomotopyGroupsPostnikovTruncEquiv n X x₀ k).symm
        (ReducedAbelianizedHomotopyGroup.map
          (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k x) =
      postnikovProj (ReducedAbelianizedHomotopyGroup X x₀) n k x := by
  rw [← killHomotopyGroupsPostnikovTruncEquiv_postnikovProj_apply n X x₀ k x,
    AddEquiv.symm_apply_apply]

/-- In every degree $k \in \mathbb{N}$, composing the inverse of
`killHomotopyGroupsPostnikovTruncEquiv` with the pushforward along
`TauCeti.killHomotopyGroupsIncl` recovers `postnikovProj`
($(\Theta^{(n)}_k)^{-1} \circ \widetilde{\pi}^{\mathrm{ab}}(j)_k = p^{(n)}_k$). -/
@[simp, grind =]
theorem killHomotopyGroupsPostnikovTruncEquiv_symm_comp_map
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    ((killHomotopyGroupsPostnikovTruncEquiv n X x₀ k).symm :
        ReducedAbelianizedHomotopyGroup (TauCeti.killHomotopyGroups (n + 1) X x₀)
          (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀ x₀) k →+
          PostnikovTrunc (ReducedAbelianizedHomotopyGroup X x₀) n k).comp
        (ReducedAbelianizedHomotopyGroup.map
          (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀).hom rfl k) =
      postnikovProj (ReducedAbelianizedHomotopyGroup X x₀) n k :=
  AddMonoidHom.ext (killHomotopyGroupsPostnikovTruncEquiv_symm_map_apply n X x₀ k)

/-- Above degree $n$ ($n < k$), the inverse of `killHomotopyGroupsPostnikovTruncEquiv` vanishes
identically. -/
theorem killHomotopyGroupsPostnikovTruncEquiv_symm_eq_zero_of_gt
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) {k : ℕ} (hk : n < k)
    (y : ReducedAbelianizedHomotopyGroup (TauCeti.killHomotopyGroups (n + 1) X x₀)
      (TauCeti.killHomotopyGroupsIncl (n + 1) X x₀ x₀) k) :
    (killHomotopyGroupsPostnikovTruncEquiv n X x₀ k).symm y = 0 :=
  postnikovTrunc_eq_zero_of_gt (ReducedAbelianizedHomotopyGroup X x₀) hk _

/-- The graded family of additive group isomorphisms `killHomotopyGroupsPostnikovTruncEquiv` is
graded bijective (`IsGradedBijective`). -/
theorem isGradedBijective_killHomotopyGroupsPostnikovTruncEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) :
    IsGradedBijective fun k ↦
      (killHomotopyGroupsPostnikovTruncEquiv n X x₀ k).toAddMonoidHom :=
  fun k ↦ (killHomotopyGroupsPostnikovTruncEquiv n X x₀ k).bijective

/-- For any pointed Hausdorff space $(X, x_0)$ and $n \in \mathbb{N}$, the reduced abelianized
homotopy groups of the topological $n$-connected cover `TauCeti.nConnectedCover` are $n$-connected
(`IsGradedConnected` at parameter $n + 1$). -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_nConnectedCover
    (n : ℕ) (X : TopCat.{u}) [T2Space X] (x₀ : X) :
    IsGradedConnected
      (ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
        (TauCeti.nConnectedCoverBasepoint n X x₀))
      (n + 1) :=
  isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton fun _ hk1 hkn ↦
    TauCeti.subsingleton_homotopyGroup_nConnectedCover n X x₀
      (Nat.ne_of_gt hk1) (Nat.le_of_lt_succ hkn)

/-- For any pointed Hausdorff space $(X, x_0)$, stage $n \in \mathbb{N}$, and degree $k \le n$, the
reduced abelianized homotopy group of `TauCeti.nConnectedCover` in degree $k$ is a
`Subsingleton`. -/
theorem subsingleton_reducedAbelianizedHomotopyGroup_nConnectedCover_of_le
    (n : ℕ) (X : TopCat.{u}) [T2Space X] (x₀ : X) {k : ℕ} (hk : k ≤ n) :
    Subsingleton
      (ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
        (TauCeti.nConnectedCoverBasepoint n X x₀) k) :=
  (isGradedConnected_reducedAbelianizedHomotopyGroup_nConnectedCover n X x₀).subsingleton_of_lt
    (Nat.lt_succ_of_le hk)

/-- For any pointed Hausdorff space $(X, x_0)$, stage $n \ge 1$, and degree $k > n$, the
homomorphism on `ReducedAbelianizedHomotopyGroup` induced by `TauCeti.nConnectedCoverProj` is
bijective. -/
theorem bijective_reducedAbelianizedHomotopyGroup_map_nConnectedCoverProj_of_gt
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) {k : ℕ} (hk : n < k) :
    Function.Bijective
      (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k) := by
  match k with
  | 0 => exact False.elim (Nat.not_lt_zero n hk)
  | 1 => exact False.elim (Nat.not_lt.mpr NeZero.one_le hk)
  | r + 2 =>
    have hbij : Function.Bijective
        (HomotopyGroup.mapHom (N := Fin (r + 2)) (TauCeti.nConnectedCoverProj n X x₀).hom
          (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀)) :=
      TauCeti.bijective_homotopyGroupMap_nConnectedCoverProj n X x₀ _ _ hk
    rw [ReducedAbelianizedHomotopyGroup.map_add_two, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_comp]
    exact (AddEquiv.bijective _).comp
      ((bijective_monoidHom_toAdditive hbij).comp (AddEquiv.bijective _))

/-- In every degree $k \in \mathbb{N}$, composing `whiteheadRetr` with the functorial pushforward
along `TauCeti.nConnectedCoverProj` is bijective. -/
theorem bijective_whiteheadRetr_comp_map_nConnectedCoverProj
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    Function.Bijective
      ((whiteheadRetr (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k).comp
        (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
          (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k)) := by
  rcases le_or_gt k n with hkn | hnk
  · have := subsingleton_reducedAbelianizedHomotopyGroup_nConnectedCover_of_le n X x₀ hkn
    have := subsingleton_whiteheadCover_of_lt (ReducedAbelianizedHomotopyGroup X x₀)
      (Nat.lt_succ_of_le hkn)
    exact Function.bijective_of_subsingleton' _
  · exact (whiteheadRetr_bijective_of_ge (ReducedAbelianizedHomotopyGroup X x₀)
      (Nat.succ_le_of_lt hnk)).comp
      (bijective_reducedAbelianizedHomotopyGroup_map_nConnectedCoverProj_of_gt n X x₀ hnk)

/-- Canonical graded additive group isomorphism identifying the reduced abelianized homotopy groups
of the topological $n$-connected cover `TauCeti.nConnectedCover` with the algebraic Whitehead
$(n + 1)$-connective cover $W_{n+1}(\widetilde{\pi}^{\mathrm{ab}}(X, x_0))$ for any pointed
Hausdorff space $(X, x_0)$ and $n \ge 1$. -/
@[expose] noncomputable def nConnectedCoverWhiteheadCoverEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
        (TauCeti.nConnectedCoverBasepoint n X x₀) k ≃+
      WhiteheadCover (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k :=
  AddEquiv.ofBijective
    ((whiteheadRetr (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k).comp
      (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k))
    (bijective_whiteheadRetr_comp_map_nConnectedCoverProj n X x₀ k)

/-- Definitional unfolding of `nConnectedCoverWhiteheadCoverEquiv` via
`AddEquiv.ofBijective`. -/
lemma nConnectedCoverWhiteheadCoverEquiv_def
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    nConnectedCoverWhiteheadCoverEquiv n X x₀ k =
      AddEquiv.ofBijective
        ((whiteheadRetr (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k).comp
          (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
            (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k))
        (bijective_whiteheadRetr_comp_map_nConnectedCoverProj n X x₀ k) :=
  rfl

/-- Evaluating `nConnectedCoverWhiteheadCoverEquiv` in any degree $k \in \mathbb{N}$ applies the
functorial pushforward along `TauCeti.nConnectedCoverProj` followed by the Whitehead retraction
$r^{(n+1)}_k$. -/
@[simp, grind =]
lemma nConnectedCoverWhiteheadCoverEquiv_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (y : ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
      (TauCeti.nConnectedCoverBasepoint n X x₀) k) :
    nConnectedCoverWhiteheadCoverEquiv n X x₀ k y =
      whiteheadRetr (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k
        (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
          (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k y) :=
  rfl

/-- Retraction factorization in every degree $k \in \mathbb{N}$: as an additive homomorphism,
`nConnectedCoverWhiteheadCoverEquiv` equals `whiteheadRetr` composed with the pushforward along
`TauCeti.nConnectedCoverProj`
($\Lambda^{(n)}_k = r^{(n+1)}_k \circ \widetilde{\pi}^{\mathrm{ab}}(p)_k$). -/
theorem toAddMonoidHom_nConnectedCoverWhiteheadCoverEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    (nConnectedCoverWhiteheadCoverEquiv n X x₀ k).toAddMonoidHom =
      (whiteheadRetr (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k).comp
        (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
          (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k) :=
  AddMonoidHom.ext (nConnectedCoverWhiteheadCoverEquiv_apply n X x₀ k)

/-- Pointwise inclusion factorization in every degree $k \in \mathbb{N}$: composing
`nConnectedCoverWhiteheadCoverEquiv` with `whiteheadIncl` recovers the pushforward along
`TauCeti.nConnectedCoverProj`
($j^{(n+1)}_k(\Lambda^{(n)}_k(y)) = \widetilde{\pi}^{\mathrm{ab}}(p)_k(y)$). -/
@[grind =]
theorem whiteheadIncl_nConnectedCoverWhiteheadCoverEquiv_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (y : ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
      (TauCeti.nConnectedCoverBasepoint n X x₀) k) :
    whiteheadIncl (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k
        (nConnectedCoverWhiteheadCoverEquiv n X x₀ k y) =
      ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k y := by
  rcases le_or_gt k n with hkn | hnk
  · have hsub := subsingleton_reducedAbelianizedHomotopyGroup_nConnectedCover_of_le n X x₀ hkn
    rw [@Subsingleton.elim _ hsub y 0, map_zero, map_zero, map_zero]
  · rw [nConnectedCoverWhiteheadCoverEquiv_apply,
      whiteheadIncl_whiteheadRetr_of_ge _ (Nat.succ_le_of_lt hnk)]

/-- In every degree $k \in \mathbb{N}$, composing `whiteheadIncl` with
`nConnectedCoverWhiteheadCoverEquiv` equals the functorial pushforward on
`ReducedAbelianizedHomotopyGroup` along `TauCeti.nConnectedCoverProj`
($j^{(n+1)}_k \circ \Lambda^{(n)}_k = \widetilde{\pi}^{\mathrm{ab}}(p)_k$). -/
@[simp, grind =]
theorem whiteheadIncl_comp_nConnectedCoverWhiteheadCoverEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    (whiteheadIncl (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k).comp
        (nConnectedCoverWhiteheadCoverEquiv n X x₀ k :
          ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
            (TauCeti.nConnectedCoverBasepoint n X x₀) k →+
            WhiteheadCover (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k) =
      ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k :=
  AddMonoidHom.ext (whiteheadIncl_nConnectedCoverWhiteheadCoverEquiv_apply n X x₀ k)

/-- Pointwise inverse inclusion compatibility in every degree $k \in \mathbb{N}$: pushing forward
the inverse of `nConnectedCoverWhiteheadCoverEquiv` along `TauCeti.nConnectedCoverProj` recovers
`whiteheadIncl`
($\widetilde{\pi}^{\mathrm{ab}}(p)_k((\Lambda^{(n)}_k)^{-1}(w)) = j^{(n+1)}_k(w)$). -/
@[simp, grind =]
theorem map_nConnectedCoverWhiteheadCoverEquiv_symm_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (w : WhiteheadCover (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k) :
    ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k
        ((nConnectedCoverWhiteheadCoverEquiv n X x₀ k).symm w) =
      whiteheadIncl (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k w := by
  rw [← whiteheadIncl_nConnectedCoverWhiteheadCoverEquiv_apply n X x₀ k,
    AddEquiv.apply_symm_apply]

/-- In every degree $k \in \mathbb{N}$, composing the pushforward along
`TauCeti.nConnectedCoverProj` with the inverse of `nConnectedCoverWhiteheadCoverEquiv` equals
`whiteheadIncl`
($\widetilde{\pi}^{\mathrm{ab}}(p)_k \circ (\Lambda^{(n)}_k)^{-1} = j^{(n+1)}_k$). -/
@[simp, grind =]
theorem map_comp_nConnectedCoverWhiteheadCoverEquiv_symm
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ) :
    (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k).comp
        ((nConnectedCoverWhiteheadCoverEquiv n X x₀ k).symm :
          WhiteheadCover (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k →+
            ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
              (TauCeti.nConnectedCoverBasepoint n X x₀) k) =
      whiteheadIncl (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k :=
  AddMonoidHom.ext (map_nConnectedCoverWhiteheadCoverEquiv_symm_apply n X x₀ k)

/-- In every degree $k \in \mathbb{N}$, applying the inverse of
`nConnectedCoverWhiteheadCoverEquiv` to `whiteheadRetr` of the pushforward along
`TauCeti.nConnectedCoverProj` recovers the original element. -/
@[grind =]
theorem nConnectedCoverWhiteheadCoverEquiv_symm_whiteheadRetr_map_apply
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) (k : ℕ)
    (y : ReducedAbelianizedHomotopyGroup (TauCeti.nConnectedCover n X x₀)
      (TauCeti.nConnectedCoverBasepoint n X x₀) k) :
    (nConnectedCoverWhiteheadCoverEquiv n X x₀ k).symm
        (whiteheadRetr (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k
          (ReducedAbelianizedHomotopyGroup.map (TauCeti.nConnectedCoverProj n X x₀).hom
            (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint n X x₀) k y)) =
      y :=
  (nConnectedCoverWhiteheadCoverEquiv n X x₀ k).symm_apply_apply y

/-- Up to degree $n$ ($k \le n$), the inverse of `nConnectedCoverWhiteheadCoverEquiv` vanishes
identically. -/
theorem nConnectedCoverWhiteheadCoverEquiv_symm_eq_zero_of_le
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) {k : ℕ} (hk : k ≤ n)
    (w : WhiteheadCover (ReducedAbelianizedHomotopyGroup X x₀) (n + 1) k) :
    (nConnectedCoverWhiteheadCoverEquiv n X x₀ k).symm w = 0 :=
  @Subsingleton.elim _
    (subsingleton_reducedAbelianizedHomotopyGroup_nConnectedCover_of_le n X x₀ hk) _ 0

/-- The graded family of additive group isomorphisms `nConnectedCoverWhiteheadCoverEquiv` is
graded bijective (`IsGradedBijective`). -/
theorem isGradedBijective_nConnectedCoverWhiteheadCoverEquiv
    (n : ℕ) [NeZero n] (X : TopCat.{u}) [T2Space X] (x₀ : X) :
    IsGradedBijective fun k ↦
      (nConnectedCoverWhiteheadCoverEquiv n X x₀ k).toAddMonoidHom :=
  fun k ↦ (nConnectedCoverWhiteheadCoverEquiv n X x₀ k).bijective

end TopologicalRealization

section Witnesses

variable (π : ℕ → Type*) [∀ k, AddCommGroup (π k)]

/-- Whenever $\pi_k$ is nontrivial and $k \le n$, the Postnikov truncation group $P_n(\pi)_k$ is
nontrivial. -/
theorem nontrivial_postnikovTrunc_of_le {n k : ℕ} [Nontrivial (π k)] (h : k ≤ n) :
    Nontrivial (PostnikovTrunc π n k) :=
  (postnikovProjEquivOfLe π h).symm.toEquiv.nontrivial

/-- Whenever $\pi_k$ is nontrivial and $n \le k$, the Whitehead connective cover group
$W_n(\pi)_k$ is nontrivial. -/
theorem nontrivial_whiteheadCover_of_ge {n k : ℕ} [Nontrivial (π k)] (h : n ≤ k) :
    Nontrivial (WhiteheadCover π n k) :=
  (whiteheadInclEquivOfGe π h).toEquiv.nontrivial

/-- Whenever $\pi_{n+1}$ is nontrivial, the single-layer Postnikov step kernel
$F^{(n)}_{n+1} = \ker(P_{n+1}(\pi)_{n+1} \to P_n(\pi)_{n+1})$ is nontrivial in degree $n + 1$. -/
theorem nontrivial_postnikovStepFiber_succ (n : ℕ) [Nontrivial (π (n + 1))] :
    Nontrivial (PostnikovStepFiber π n (n + 1)) :=
  (postnikovStepFiberEquiv π n).toEquiv.nontrivial

/-- Concrete nontriviality witness: on the constant integer family $k \mapsto \mathbb{Z}$, the
Postnikov truncation $P_n(\mathbb{Z})_k$ is nontrivial for every $k \le n$. -/
theorem nontrivial_postnikovTrunc_int_of_le {n k : ℕ} (h : k ≤ n) :
    Nontrivial (PostnikovTrunc (fun _ : ℕ ↦ ℤ) n k) :=
  nontrivial_postnikovTrunc_of_le (fun _ : ℕ ↦ ℤ) h

/-- Concrete nontriviality witness: on the constant integer family $k \mapsto \mathbb{Z}$, the
Whitehead connective cover $W_n(\mathbb{Z})_k$ is nontrivial for every $n \le k$. -/
theorem nontrivial_whiteheadCover_int_of_ge {n k : ℕ} (h : n ≤ k) :
    Nontrivial (WhiteheadCover (fun _ : ℕ ↦ ℤ) n k) :=
  nontrivial_whiteheadCover_of_ge (fun _ : ℕ ↦ ℤ) h

/-- Concrete nontriviality witness: on the constant integer family $k \mapsto \mathbb{Z}$, the
Postnikov step kernel $F^{(n)}_{n+1}(\mathbb{Z})$ is nontrivial in degree $n + 1$. -/
theorem nontrivial_postnikovStepFiber_int_succ (n : ℕ) :
    Nontrivial (PostnikovStepFiber (fun _ : ℕ ↦ ℤ) n (n + 1)) :=
  nontrivial_postnikovStepFiber_succ (fun _ : ℕ ↦ ℤ) n

/-- Concrete non-vacuity witness: on the constant integer family $k \mapsto \mathbb{Z}$, the
complementary short exact sequence at stage $n$ holds in every degree $k \in \mathbb{N}$. -/
theorem isShortExactAddHom_whiteheadIncl_postnikovProj_int (n k : ℕ) :
    IsShortExactAddHom
      (whiteheadIncl (fun _ : ℕ ↦ ℤ) (n + 1) k)
      (postnikovProj (fun _ : ℕ ↦ ℤ) n k) :=
  isShortExactAddHom_whiteheadIncl_postnikovProj (fun _ : ℕ ↦ ℤ) n k

/-- Concrete non-vacuity witness: on the constant integer family $k \mapsto \mathbb{Z}$, the
single-step Whitehead transition sequence at stage $n$ is short exact in every degree
$k \in \mathbb{N}$. -/
theorem isShortExactAddHom_whiteheadStep_postnikovProj_int (n k : ℕ) :
    IsShortExactAddHom
      (whiteheadStep (fun _ : ℕ ↦ ℤ) n k)
      (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n k) :=
  isShortExactAddHom_whiteheadStep_postnikovProj (fun _ : ℕ ↦ ℤ) n k

/-- Concrete non-tautology witness: two identity homomorphisms on $\mathbb{Z}$ do not form a short
exact sequence. -/
theorem not_isShortExactAddHom_id_int :
    ¬ IsShortExactAddHom (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ) :=
  fun h ↦ Int.one_ne_zero (h.apply_apply_eq_zero 1)

/-- Concrete non-vacuity witness for `IsEilenbergMacLaneGraded`: the Postnikov step kernel of the
constant integer family $k \mapsto \mathbb{Z}$ at stage $n$ is a graded $K(\mathbb{Z}, n+1)$ group
family. -/
theorem isEilenbergMacLaneGraded_postnikovStepFiber_int (n : ℕ) :
    IsEilenbergMacLaneGraded ℤ (n + 1) (PostnikovStepFiber (fun _ : ℕ ↦ ℤ) n)
      (postnikovStepFiberEquiv (fun _ : ℕ ↦ ℤ) n).symm.toAddMonoidHom
      (postnikovStepFiberEquiv (fun _ : ℕ ↦ ℤ) n).toAddMonoidHom :=
  isEilenbergMacLaneGraded_postnikovStepFiber (fun _ : ℕ ↦ ℤ) n

/-- Non-tautology witness for `PostnikovStepFiber`: when $\pi_{n+1}$ is nontrivial and
$m \ne n + 1$, the Postnikov step kernel $F^{(n)}$ is not a graded Eilenberg–Mac Lane
$K(\pi_{n+1}, m)$ group family for any homomorphisms $\iota, \rho$. -/
theorem not_isEilenbergMacLaneGraded_postnikovStepFiber_of_ne {n m : ℕ} [Nontrivial (π (n + 1))]
    (hm : m ≠ n + 1) (ι : π (n + 1) →+ PostnikovStepFiber π n m)
    (ρ : PostnikovStepFiber π n m →+ π (n + 1)) :
    ¬ IsEilenbergMacLaneGraded (π (n + 1)) m (PostnikovStepFiber π n) ι ρ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : π (n + 1))
  have hzero : (postnikovStepFiberEquiv π n).symm g = 0 :=
    h.eq_zero_of_ne hm.symm ((postnikovStepFiberEquiv π n).symm g)
  exact hg ((postnikovStepFiberEquiv π n).symm.map_eq_zero_iff.mp hzero)

/-- Concrete non-tautology witness for `IsEilenbergMacLaneGraded`: for any additive homomorphisms
$\iota, \rho : \mathbb{Z} \to \mathbb{Z}$, the constant integer family $k \mapsto \mathbb{Z}$ is not
a graded Eilenberg–Mac Lane $K(\mathbb{Z}, 0)$ group family because it does not vanish in degree
$1$. -/
theorem not_isEilenbergMacLaneGraded_const_int (ι ρ : ℤ →+ ℤ) :
    ¬ IsEilenbergMacLaneGraded ℤ 0 (fun _ : ℕ ↦ ℤ) ι ρ :=
  fun h ↦ Int.one_ne_zero (h.eq_zero_of_ne (Nat.succ_ne_zero 0) (1 : ℤ))

end Witnesses

end PaperLib.AlgebraicTopology
