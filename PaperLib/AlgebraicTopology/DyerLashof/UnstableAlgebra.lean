module

public import PaperLib.AlgebraicTopology.DyerLashof.MayHopf
public import PaperLib.AlgebraicTopology.DyerLashof.Nishida

import PaperLib.AlgebraicTopology.DyerLashof.KahnPriddy
import PaperLib.AlgebraicTopology.DyerLashof.MadsenPrimitive

/-!
# Kochman's Kudo–Araki Algebra and May's Free Unstable Dyer–Lashof Algebra $\mathbb{P}_0$

Completes the Kudo–Araki Dyer–Lashof algebra structure on Kochman's exterior homology model
$\Lambda_{\mathrm{SO}} = H_*(\mathrm{SO}; \mathbb{F}_2)$ and constructs May's free unstable graded
Kudo–Araki Dyer–Lashof algebra $\mathbb{P}_0 = \mathbb{F}_2[X_J \mid J \in \mathcal{G}_0]$ generated
by a single degree-$0$ basepoint variable $X_{[]}$, together with the injective
$\mathcal{R}$-intertwining linear transport $\Psi \colon \mathcal{R} \to \mathbb{P}_0$.

## Main declarations
- `dyerLashof_kochmanGen_of_one_le`, `KochmanSO.instIsKudoArakiAlgebra`,
  `dyerLashof_eight_three_kochmanGen_two`, `dyerLashof_eight_three_kochmanGen_two_ne_zero`:
  Kudo–Araki Dyer–Lashof algebra instance and non-vanishing Adem witness on `KochmanSO`.
- `MayFreeUnstableAlgebra`, `mayFreeGen`, `mayFreeBasepointIndex`, `mayFreeBasepoint`,
  `mayFreeWeight`, `mayToFreeUnstableLinear`, `mayToFreeUnstableLinear_injective`, `mayFreeGenQ`:
  polynomial carrier $\mathbb{P}_0$, strictly allowable generators, and linear transport from
  May's Dyer–Lashof algebra $\mathcal{R}$.
- `instDyerLashofOpsMayFreeUnstableAlgebra`, `instDyerLashofGradingMayFreeUnstableAlgebra`,
  `instIsUnstableDyerLashofAlgebraMayFreeUnstableAlgebra`, `mayToFreeUnstableLinear_mayQ_mul`,
  `mayToFreeUnstableLinear_mayWord_mul`, `dyerLashofWord_mayFreeBasepoint`,
  `dyerLashofWord_doublingEquiv_mayFreeBasepoint`,
  `instIsKudoArakiAlgebraMayFreeUnstableAlgebra` (in `namespace AlgebraicTopology`).
-/

@[expose] public section

namespace AlgebraicTopology

section KochmanKudoAraki

/-- For $1 \le s$ and all $d \in \mathbb{N}_+$, $Q^s(e_{\{d\}}) = \binom{s - 1}{d} e_{\{s + d\}}$
in `KochmanSO` (vanishing automatically when $s \le d$). -/
@[grind =] theorem dyerLashof_kochmanGen_of_one_le {s : ℕ} (hs : 1 ≤ s) (d : ℕ+) :
    DyerLashofOps.dyerLashof s (kochmanGen d) =
      ((s - 1).choose (d : ℕ) : ZMod 2) • kochmanGen (s + (d : ℕ)).toPNat' := by
  rw [dyerLashof_kochmanGen]; split_ifs with hds
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : s - 1 < (d : ℕ)), Nat.cast_zero, zero_smul]

namespace KochmanSO

/-- `KochmanSO` forms a Kudo–Araki Dyer–Lashof algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsKudoArakiAlgebra : IsKudoArakiAlgebra KochmanSO := by
  refine isKudoArakiAlgebra_of_adjoin_eq_top (G := Set.range kochmanGen)
    (fun _ ⟨d, h⟩ ↦ h ▸ ⟨(d : ℕ), kochmanGen_mem_dlHomogeneous d⟩) ?_ kochmanGen_adjoin_eq_top
  rintro _ ⟨d, rfl⟩; intro r s hrs
  have hsmul (t : ℕ) (c : ZMod 2) (z : KochmanSO) :
      DyerLashofOps.dyerLashof t (c • z) = c • DyerLashofOps.dyerLashof t z :=
    (DyerLashofOps.dyerLashofLinear t).map_smul c z
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [dyerLashof_kochmanGen, ite_eq_right (Nat.not_lt_zero _), map_zero]; symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : kudoArakiCoeff r 0 j = 0
    · rw [hj, zero_smul]
    · have hrj := le_two_mul_of_kudoArakiCoeff_ne_zero hj
      rw [dyerLashof_kochmanGen]; split_ifs with hdj
      · rw [hsmul, dyerLashof_kochmanGen, PNat.toPNat'_coe (by omega : 0 < j + (d : ℕ)),
          ite_eq_right (by have := d.pos; omega), smul_zero, smul_zero]
      · rw [map_zero, smul_zero]
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hr : 1 ≤ r := by omega
    rw [dyerLashof_kochmanGen_of_one_le hs, hsmul, dyerLashof_kochmanGen_of_one_le hr,
      PNat.toPNat'_coe (by omega : 0 < s + (d : ℕ)), smul_smul,
      (by omega : r + (s + (d : ℕ)) = r + s + (d : ℕ)),
      choose_sub_one_mul_choose_eq_sum_kudoArakiCoeff hs hrs (d : ℕ), Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : kudoArakiCoeff r s j = 0
    · simp [hj]
    · have hj1 : 1 ≤ j := by have := succ_le_of_kudoArakiCoeff_ne_zero hj; omega
      have hjlt : j < r + s := lt_add_of_kudoArakiCoeff_ne_zero hj
      rw [dyerLashof_kochmanGen_of_one_le hj1, hsmul,
        dyerLashof_kochmanGen_of_one_le (by omega : 1 ≤ r + s - j),
        PNat.toPNat'_coe (by omega : 0 < j + (d : ℕ)), smul_smul, smul_smul, mul_assoc,
        (by omega : r + s - j + (j + (d : ℕ)) = r + s + (d : ℕ))]

end KochmanSO

/-- Active Kudo–Araki Adem evaluation witness in `KochmanSO`:
$Q^8(Q^3(e_{\{2\}})) = Q^7(Q^4(e_{\{2\}})) = e_{\{13\}}$. -/
theorem dyerLashof_eight_three_kochmanGen_two :
    DyerLashofOps.dyerLashof 8 (DyerLashofOps.dyerLashof 3 (kochmanGen 2)) = kochmanGen 13 ∧
    DyerLashofOps.dyerLashof 7 (DyerLashofOps.dyerLashof 4 (kochmanGen 2)) = kochmanGen 13 := by
  have hc3 : (((3 - 1).choose 2 : ℕ) : ZMod 2) = 1 := by decide
  have hc8 : (((8 - 1).choose 5 : ℕ) : ZMod 2) = 1 := by decide
  have hc4 : (((4 - 1).choose 2 : ℕ) : ZMod 2) = 1 := by decide
  have hc7 : (((7 - 1).choose 6 : ℕ) : ZMod 2) = 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [dyerLashof_kochmanGen, show ((2 : ℕ+) : ℕ) = 2 from rfl, ite_eq_left (by decide), hc3,
      one_smul, show Nat.toPNat' (3 + 2) = (5 : ℕ+) by decide, dyerLashof_kochmanGen,
      show ((5 : ℕ+) : ℕ) = 5 from rfl, ite_eq_left (by decide), hc8, one_smul,
      show Nat.toPNat' (8 + 5) = (13 : ℕ+) by decide]
  · rw [dyerLashof_kochmanGen, show ((2 : ℕ+) : ℕ) = 2 from rfl, ite_eq_left (by decide), hc4,
      one_smul, show Nat.toPNat' (4 + 2) = (6 : ℕ+) by decide, dyerLashof_kochmanGen,
      show ((6 : ℕ+) : ℕ) = 6 from rfl, ite_eq_left (by decide), hc7, one_smul,
      show Nat.toPNat' (7 + 6) = (13 : ℕ+) by decide]

/-- Non-vanishing Kudo–Araki Adem witness in `KochmanSO`: $Q^8(Q^3(e_{\{2\}})) \neq 0$. -/
theorem dyerLashof_eight_three_kochmanGen_two_ne_zero :
    DyerLashofOps.dyerLashof 8 (DyerLashofOps.dyerLashof 3 (kochmanGen 2)) ≠ 0 := by
  rw [dyerLashof_eight_three_kochmanGen_two.1, kochmanGen_def, kochmanBasis_def]
  intro h; simpa using congr_arg (fun z : KochmanSO ↦ z.toFinsupp {13}) h

end KochmanKudoAraki

section MayFreeUnstableAlgebra

/-- May's free unstable Kudo–Araki Dyer–Lashof algebra $\mathbb{P}_0 =
\mathbb{F}_2[X_J \mid J \in \mathcal{G}_0]$ generated by a single degree-$0$ class $X_{[]}$. -/
abbrev MayFreeUnstableAlgebra : Type := MvPolynomial StrictlyAllowableGen (ZMod 2)

/-- Polynomial generator $X_J \in \mathbb{P}_0$ indexed by $J \in \mathcal{G}_0$. -/
noncomputable def mayFreeGen (J : StrictlyAllowableGen) : MayFreeUnstableAlgebra :=
  MvPolynomial.X J

/-- Definitional unfolding of `mayFreeGen J` as `MvPolynomial.X J`. -/
lemma mayFreeGen_def (J : StrictlyAllowableGen) : mayFreeGen J = MvPolynomial.X J := rfl

/-- The empty strictly allowable index $[] \in \mathcal{G}_0$ indexing the degree-$0$ basepoint. -/
def mayFreeBasepointIndex : StrictlyAllowableGen := ⟨[], isAllowableMultiIndex_nil 2, trivial⟩

/-- The underlying list of `mayFreeBasepointIndex` is `[]`. -/
@[simp, grind =] theorem mayFreeBasepointIndex_coe : mayFreeBasepointIndex.1 = [] := rfl

/-- Fundamental degree-$0$ polynomial generator $X_{[]} \in \mathbb{P}_0$. -/
noncomputable def mayFreeBasepoint : MayFreeUnstableAlgebra := mayFreeGen mayFreeBasepointIndex

/-- Definitional unfolding of `mayFreeBasepoint` as `mayFreeGen mayFreeBasepointIndex`. -/
lemma mayFreeBasepoint_def : mayFreeBasepoint = mayFreeGen mayFreeBasepointIndex := rfl

/-- Homogeneous topological weight $\mathrm{wt}(J) = \deg(J)$ on $\mathcal{G}_0$. -/
def mayFreeWeight (J : StrictlyAllowableGen) : ℕ := multiIndexDegree J.1

/-- Definitional unfolding of `mayFreeWeight J` as `multiIndexDegree J.1`. -/
lemma mayFreeWeight_def (J : StrictlyAllowableGen) : mayFreeWeight J = multiIndexDegree J.1 := rfl

/-- The basepoint index `mayFreeBasepointIndex` has weight $0$. -/
@[simp, grind =] theorem mayFreeWeight_basepointIndex : mayFreeWeight mayFreeBasepointIndex = 0 :=
  rfl

/-- May's $\mathbb{Z}/2\mathbb{Z}$-linear transport $\Psi \colon \mathcal{R} \to \mathbb{P}_0$
sending the basis element $Q^{\Phi(m, J)}$ to $X_J^{2^m}$. -/
noncomputable def mayToFreeUnstableLinear : DyerLashofAlgebra →ₗ[ZMod 2] MayFreeUnstableAlgebra :=
  mayAlgebraBasis.constr (ZMod 2) fun I : AllowableBasisIndex ↦
    mayFreeGen (doublingEquiv.symm I).2 ^ (2 ^ (doublingEquiv.symm I).1)

/-- Definitional unfolding of `mayToFreeUnstableLinear` via `mayAlgebraBasis.constr`. -/
lemma mayToFreeUnstableLinear_def : mayToFreeUnstableLinear =
    mayAlgebraBasis.constr (ZMod 2) fun I : AllowableBasisIndex ↦
      mayFreeGen (doublingEquiv.symm I).2 ^ (2 ^ (doublingEquiv.symm I).1) := rfl

/-- Evaluation of `mayToFreeUnstableLinear` on a basis word `mayWord I.1`. -/
@[grind =] theorem mayToFreeUnstableLinear_allowableBasisIndex (I : AllowableBasisIndex) :
    mayToFreeUnstableLinear (mayWord I.1) =
      mayFreeGen (doublingEquiv.symm I).2 ^ (2 ^ (doublingEquiv.symm I).1) := by
  rw [← mayAlgebraBasis_apply I, mayToFreeUnstableLinear_def, Module.Basis.constr_basis]

/-- Under `mayToFreeUnstableLinear`, $Q^{\Phi(m, J)}$ maps to $X_J^{2^m}$. -/
@[grind =] theorem mayToFreeUnstableLinear_doublingEquiv (m : ℕ) (J : StrictlyAllowableGen) :
    mayToFreeUnstableLinear (mayWord (doublingEquiv (m, J)).1) = mayFreeGen J ^ (2 ^ m) := by
  rw [mayToFreeUnstableLinear_allowableBasisIndex (doublingEquiv (m, J)), Equiv.symm_apply_apply]

/-- `mayToFreeUnstableLinear` maps a strictly allowable generator word $Q^J$ to $X_J$. -/
@[simp, grind =] theorem mayToFreeUnstableLinear_gen (J : StrictlyAllowableGen) :
    mayToFreeUnstableLinear (mayWord J.1) = mayFreeGen J := by
  have h0 : (doublingEquiv (0, J)).1 = J.1 := by simp
  simpa [h0] using mayToFreeUnstableLinear_doublingEquiv 0 J

/-- `mayToFreeUnstableLinear` maps $1 \in \mathcal{R}$ to the basepoint generator $X_{[]}$. -/
@[simp, grind =] theorem mayToFreeUnstableLinear_one :
    mayToFreeUnstableLinear 1 = mayFreeBasepoint := by
  simpa [mayFreeBasepoint_def] using mayToFreeUnstableLinear_gen mayFreeBasepointIndex

/-- `mayToFreeUnstableLinear` is injective, as distinct `AllowableBasisIndex` elements map to
distinct pure-power monomials $X_J^{2^m}$. -/
theorem mayToFreeUnstableLinear_injective : Function.Injective mayToFreeUnstableLinear := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker] at hx
  have hrepr : (mayAlgebraBasis.repr x).sum (fun I c ↦ c • mayAlgebraBasis I) = x := by
    simpa [Finsupp.linearCombination_apply] using mayAlgebraBasis.linearCombination_repr x
  rw [← hrepr] at hx ⊢; rw [Finsupp.sum, map_sum] at hx; rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun I₀ hI₀ ↦ ?_
  let p₀ := doublingEquiv.symm I₀
  let L := MvPolynomial.lcoeff (ZMod 2) (Finsupp.single p₀.2 (2 ^ p₀.1))
  have hc := congr_arg L hx
  rw [map_zero, map_sum] at hc
  have hsingle : ∀ I ∈ (mayAlgebraBasis.repr x).support, I ≠ I₀ →
      L (mayToFreeUnstableLinear (mayAlgebraBasis.repr x I • mayAlgebraBasis I)) = 0 :=
    fun I _ hne ↦ by
      rw [map_smul, map_smul, mayAlgebraBasis_apply, mayToFreeUnstableLinear_allowableBasisIndex,
        mayFreeGen_def, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X_pow, ite_eq_right,
        smul_zero]
      intro heq; apply hne; apply doublingEquiv.symm.injective
      rcases (Finsupp.single_eq_single_iff _ _ _ _).mp heq with ⟨hJ, hpow⟩ | ⟨h0, _⟩
      · exact Prod.ext (Nat.pow_right_injective le_rfl hpow) hJ
      · exact absurd h0 (Nat.ne_of_gt (Nat.two_pow_pos _))
  rw [Finset.sum_eq_single I₀ hsingle (fun hm ↦ (hm hI₀).elim), map_smul, map_smul,
    mayAlgebraBasis_apply, mayToFreeUnstableLinear_allowableBasisIndex, mayFreeGen_def,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X_pow, ite_eq_left rfl, smul_eq_mul,
    mul_one] at hc
  rw [hc, zero_smul]

/-- Defining generator Dyer–Lashof values $q_0(r, J) = \Psi(Q^r \cdot Q^J) \in \mathbb{P}_0$. -/
noncomputable def mayFreeGenQ (r : ℕ) (J : StrictlyAllowableGen) : MayFreeUnstableAlgebra :=
  mayToFreeUnstableLinear (mayQ r * mayWord J.1)

/-- Definitional unfolding of `mayFreeGenQ r J` as
`mayToFreeUnstableLinear (mayQ r * mayWord J.1)`. -/
lemma mayFreeGenQ_def (r : ℕ) (J : StrictlyAllowableGen) :
    mayFreeGenQ r J = mayToFreeUnstableLinear (mayQ r * mayWord J.1) := rfl

/-- Expression of `mayFreeGenQ r J` as the image of `mayWord (r :: J.1)`. -/
theorem mayFreeGenQ_eq_mayWord (r : ℕ) (J : StrictlyAllowableGen) :
    mayFreeGenQ r J = mayToFreeUnstableLinear (mayWord (r :: J.1)) := by
  rw [mayFreeGenQ_def, mayWord_cons]

private lemma isWeightedHomogeneous_X_pow {σ : Type*} (w : σ → ℕ) (k : σ) :
    ∀ n : ℕ, (MvPolynomial.X k ^ n : MvPolynomial σ (ZMod 2)).IsWeightedHomogeneous w (n * w k)
  | 0 => by simpa using MvPolynomial.isWeightedHomogeneous_one (ZMod 2) w
  | n + 1 => by
    rw [pow_succ, (by ring : (n + 1) * w k = n * w k + w k)]
    exact (isWeightedHomogeneous_X_pow w k n).mul (MvPolynomial.isWeightedHomogeneous_X _ w k)

private lemma isWeightedHomogeneous_mayToFreeUnstableLinear_word (I : List ℕ) :
    (mayToFreeUnstableLinear (mayWord I)).IsWeightedHomogeneous mayFreeWeight
      (multiIndexDegree I) := by
  rw [mayWord_eq_sum_filter_rewriteAllowableFinsupp, map_sum]
  refine Submodule.sum_mem (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) mayFreeWeight _)
    fun W hW ↦ ?_
  obtain ⟨hW_supp, hex⟩ := Finset.mem_filter.mp hW
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  let W_idx : AllowableBasisIndex :=
    ⟨W, isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp hW_supp, hex⟩
  let p := doublingEquiv.symm W_idx
  have hp : doublingEquiv p = W_idx := doublingEquiv.apply_symm_apply W_idx
  have hdeg : 2 ^ p.1 * mayFreeWeight p.2 = multiIndexDegree I := by
    rw [mayFreeWeight_def, ← multiIndexDegree_doublingEquiv p.1 p.2, hp]
    exact multiIndexDegree_of_mem_support_rewriteAllowableFinsupp hW_supp
  change (mayToFreeUnstableLinear (mayWord W_idx.1)).IsWeightedHomogeneous mayFreeWeight _
  rw [mayToFreeUnstableLinear_allowableBasisIndex, mayFreeGen_def, ← hdeg]
  exact isWeightedHomogeneous_X_pow mayFreeWeight p.2 (2 ^ p.1)

/-- `mayFreeGenQ r J` is weighted homogeneous of degree `mayFreeWeight J + r`. -/
theorem isWeightedHomogeneous_mayFreeGenQ (r : ℕ) (J : StrictlyAllowableGen) :
    (mayFreeGenQ r J).IsWeightedHomogeneous mayFreeWeight (mayFreeWeight J + r) := by
  rw [mayFreeGenQ_eq_mayWord, mayFreeWeight_def, add_comm]
  exact isWeightedHomogeneous_mayToFreeUnstableLinear_word (r :: J.1)

/-- Below `mayFreeWeight J`, `mayFreeGenQ r J` vanishes. -/
theorem mayFreeGenQ_eq_zero_of_lt {r : ℕ} {J : StrictlyAllowableGen} (hr : r < mayFreeWeight J) :
    mayFreeGenQ r J = 0 := by
  rw [mayFreeGenQ_eq_mayWord, mayWord_eq_zero_of_not_hasAllowableExcessGe
    (by rw [hasAllowableExcessGe_cons]; rw [mayFreeWeight_def] at hr; omega), map_zero]

/-- In top unstable degree `mayFreeWeight J`, `mayFreeGenQ` squares `mayFreeGen J`. -/
@[simp, grind =] theorem mayFreeGenQ_self (J : StrictlyAllowableGen) :
    mayFreeGenQ (mayFreeWeight J) J = mayFreeGen J ^ 2 := by
  have h1 : (doublingEquiv (1, J)).1 = mayFreeWeight J :: J.1 := by simp [mayFreeWeight_def]
  rw [mayFreeGenQ_eq_mayWord, ← h1, mayToFreeUnstableLinear_doublingEquiv, pow_one]

/-- Cartan-extended `DyerLashofOps` on `MayFreeUnstableAlgebra`. -/
noncomputable instance instDyerLashofOpsMayFreeUnstableAlgebra :
    DyerLashofOps MayFreeUnstableAlgebra :=
  DyerLashofOps.ofMvPolynomial mayFreeGenQ

/-- Canonical topological weight `DyerLashofGrading` on `MayFreeUnstableAlgebra`. -/
noncomputable instance instDyerLashofGradingMayFreeUnstableAlgebra :
    DyerLashofGrading MayFreeUnstableAlgebra where
  dlHomogeneous := MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) mayFreeWeight

/-- Action of `DyerLashofOps.dyerLashof s` on a polynomial generator `mayFreeGen J`. -/
@[simp, grind =] theorem dyerLashof_mayFreeGen (s : ℕ) (J : StrictlyAllowableGen) :
    DyerLashofOps.dyerLashof s (mayFreeGen J) = mayFreeGenQ s J := by
  rw [mayFreeGen_def]; exact mvPolyDyerLashof_X mayFreeGenQ s J

/-- Membership in `dlHomogeneous d` on `MayFreeUnstableAlgebra` is `mayFreeWeight`-homogeneity. -/
@[simp, grind =] theorem mem_dlHomogeneous_mayFreeUnstableAlgebra_iff (d : ℕ)
    (P : MayFreeUnstableAlgebra) :
    P ∈ dlHomogeneous d ↔ P.IsWeightedHomogeneous mayFreeWeight d :=
  MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) mayFreeWeight d P

/-- Every generator $X_J \in \mathbb{P}_0$ is homogeneous of degree `mayFreeWeight J`. -/
theorem mayFreeGen_mem_dlHomogeneous (J : StrictlyAllowableGen) :
    mayFreeGen J ∈ dlHomogeneous (mayFreeWeight J) :=
  MvPolynomial.isWeightedHomogeneous_X (ZMod 2) mayFreeWeight J

private def IsUnstableMvPolyElem (d : ℕ) (P : MayFreeUnstableAlgebra) : Prop :=
  (∀ s : ℕ, (DyerLashofOps.dyerLashof s P).IsWeightedHomogeneous mayFreeWeight (d + s)) ∧
  (∀ {s : ℕ}, s < d → DyerLashofOps.dyerLashof s P = 0) ∧
  DyerLashofOps.dyerLashof d P = P ^ 2

private lemma isUnstableMvPolyElem_zero (d : ℕ) :
    IsUnstableMvPolyElem d (0 : MayFreeUnstableAlgebra) :=
  ⟨fun s ↦ by rw [map_zero]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ (d + s),
   fun _ ↦ map_zero _, by rw [map_zero, zero_pow (by decide)]⟩

private lemma isUnstableMvPolyElem_one : IsUnstableMvPolyElem 0 (1 : MayFreeUnstableAlgebra) := by
  refine ⟨fun s ↦ ?_, fun h ↦ by omega, by simp⟩
  rw [DyerLashofOps.dyerLashof_one]; rcases s with _ | s <;>
    [exact MvPolynomial.isWeightedHomogeneous_one _ _;
     exact MvPolynomial.isWeightedHomogeneous_zero _ _ _]

private lemma isUnstableMvPolyElem_add {d : ℕ} {P Q : MayFreeUnstableAlgebra}
    (hP : IsUnstableMvPolyElem d P) (hQ : IsUnstableMvPolyElem d Q) :
    IsUnstableMvPolyElem d (P + Q) :=
  ⟨fun s ↦ by rw [map_add]; exact (hP.1 s).add (hQ.1 s),
   fun hs ↦ by rw [map_add, hP.2.1 hs, hQ.2.1 hs, add_zero],
   by rw [map_add, hP.2.2, hQ.2.2, CharTwo.add_sq]⟩

private lemma isUnstableMvPolyElem_mul {d e : ℕ} {P Q : MayFreeUnstableAlgebra}
    (hP : IsUnstableMvPolyElem d P) (hQ : IsUnstableMvPolyElem e Q) :
    IsUnstableMvPolyElem (d + e) (P * Q) := by
  refine ⟨fun s ↦ ?_, fun {s} hs ↦ ?_, ?_⟩
  · rw [DyerLashofOps.dyerLashof_mul]
    refine Submodule.sum_mem (MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) mayFreeWeight _)
      fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    exact (by omega : (d + a) + (e + (s - a)) = d + e + s) ▸ (hP.1 a).mul (hQ.1 (s - a))
  · rw [DyerLashofOps.dyerLashof_mul]; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    rcases (by omega : a < d ∨ s - a < e) with h1 | h2 <;>
      [rw [hP.2.1 h1, zero_mul]; rw [hQ.2.1 h2, mul_zero]]
  · rw [DyerLashofOps.dyerLashof_mul, Finset.sum_eq_single d
      (fun a ha hne ↦ by
        rw [Finset.mem_range] at ha
        rcases (by omega : a < d ∨ d + e - a < e) with h1 | h2 <;>
          [rw [hP.2.1 h1, zero_mul]; rw [hQ.2.1 h2, mul_zero]])
      (fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim),
      Nat.add_sub_cancel_left, hP.2.2, hQ.2.2, mul_pow]

private lemma isUnstableMvPolyElem_X_pow (J : StrictlyAllowableGen) :
    ∀ b : ℕ, IsUnstableMvPolyElem (b * mayFreeWeight J) (MvPolynomial.X J ^ b)
  | 0 => by simpa using isUnstableMvPolyElem_one
  | b + 1 => by
    have hX : IsUnstableMvPolyElem (mayFreeWeight J) (MvPolynomial.X J) := by
      refine ⟨fun s ↦ ?_, fun hs ↦ ?_, ?_⟩
      · rw [← mayFreeGen_def, dyerLashof_mayFreeGen]; exact isWeightedHomogeneous_mayFreeGenQ s J
      · rw [← mayFreeGen_def, dyerLashof_mayFreeGen]; exact mayFreeGenQ_eq_zero_of_lt hs
      · rw [← mayFreeGen_def, dyerLashof_mayFreeGen, mayFreeGenQ_self]
    rw [pow_succ, (by ring : (b + 1) * mayFreeWeight J = b * mayFreeWeight J + mayFreeWeight J)]
    exact isUnstableMvPolyElem_mul (isUnstableMvPolyElem_X_pow J b) hX

private lemma isUnstableMvPolyElem_monomial (m : StrictlyAllowableGen →₀ ℕ) (c : ZMod 2) :
    IsUnstableMvPolyElem (Finsupp.weight mayFreeWeight m) (MvPolynomial.monomial m c) := by
  induction m using Finsupp.induction with
  | zero =>
    have hC : MvPolynomial.monomial (0 : StrictlyAllowableGen →₀ ℕ) c = MvPolynomial.C c := rfl
    rw [map_zero, hC]; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · rw [map_zero]; exact isUnstableMvPolyElem_zero 0
    · rw [map_one]; exact isUnstableMvPolyElem_one
  | single_add J b s _ _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single J b + s) c =
        MvPolynomial.X J ^ b * MvPolynomial.monomial s c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [map_add, Finsupp.weight_single, smul_eq_mul, hmon]
    exact isUnstableMvPolyElem_mul (isUnstableMvPolyElem_X_pow J b) ih

/-- `MayFreeUnstableAlgebra` forms an unstable graded Dyer–Lashof algebra over
$\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsUnstableDyerLashofAlgebraMayFreeUnstableAlgebra :
    IsUnstableDyerLashofAlgebra MayFreeUnstableAlgebra := by
  have hall : ∀ {d : ℕ} {P : MayFreeUnstableAlgebra},
      P.IsWeightedHomogeneous mayFreeWeight d → IsUnstableMvPolyElem d P := fun {d P} hP ↦
    MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun Q _ ↦ IsUnstableMvPolyElem d Q)
      (isUnstableMvPolyElem_zero d) (fun _ _ _ _ ih1 ih2 ↦ isUnstableMvPolyElem_add ih1 ih2)
      (fun m c hm ↦ by rw [← hm]; exact isUnstableMvPolyElem_monomial m c) hP
  exact
    { one_mem_dlHomogeneous_zero := MvPolynomial.isWeightedHomogeneous_one (ZMod 2) mayFreeWeight
      mul_mem_dlHomogeneous := fun hx hy ↦ hx.mul hy
      dyerLashof_mem_dlHomogeneous := fun s {_ _} hx ↦ (hall hx).1 s
      dyerLashof_eq_zero_of_lt := fun hlt hx ↦ (hall hx).2.1 hlt
      dyerLashof_self_eq_sq := fun hx ↦ (hall hx).2.2 }

private lemma mayQ_mul_mayWord_eq_zero_of_lt {a : ℕ} {I : List ℕ} (h : a < multiIndexDegree I) :
    mayQ a * mayWord I = 0 := by
  rw [← mayWord_cons]
  exact mayWord_eq_zero_of_not_hasAllowableExcessGe (by rw [hasAllowableExcessGe_cons]; omega)

private lemma mayToFreeUnstableLinear_cons_degree_basis (I : AllowableBasisIndex) :
    mayToFreeUnstableLinear (mayWord (multiIndexDegree I.1 :: I.1)) =
      mayToFreeUnstableLinear (mayWord I.1) ^ 2 := by
  rcases hp_eq : doublingEquiv.symm I with ⟨m, K⟩
  have hp : doublingEquiv (m, K) = I := by rw [← hp_eq, doublingEquiv.apply_symm_apply]
  have hcons : multiIndexDegree I.1 :: I.1 = (doublingEquiv (m + 1, K)).1 := by
    rw [← hp, multiIndexDegree_doublingEquiv]; simp
  rw [hcons, ← hp, mayToFreeUnstableLinear_doublingEquiv, mayToFreeUnstableLinear_doublingEquiv,
    pow_succ, pow_mul]

private lemma mayToFreeUnstableLinear_cons_multiIndexDegree (I : List ℕ) :
    mayToFreeUnstableLinear (mayWord (multiIndexDegree I :: I)) =
      mayToFreeUnstableLinear (mayWord I) ^ 2 := by
  rw [mayWord_cons, mayWord_eq_sum_filter_rewriteAllowableFinsupp I, Finset.mul_sum, map_sum,
    map_sum, CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  obtain ⟨hW_supp, hex⟩ := Finset.mem_filter.mp hW
  let W_idx : AllowableBasisIndex :=
    ⟨W, isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp hW_supp, hex⟩
  have hdeg : multiIndexDegree I = multiIndexDegree W :=
    (multiIndexDegree_of_mem_support_rewriteAllowableFinsupp hW_supp).symm
  rw [mul_smul_comm, map_smul, map_smul, smul_pow, ← mayWord_cons, hdeg]
  change _ • mayToFreeUnstableLinear (mayWord (multiIndexDegree W_idx.1 :: W_idx.1)) = _
  rw [mayToFreeUnstableLinear_cons_degree_basis W_idx]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (rewriteAllowableFinsupp I W) with h0 | h1 <;>
    [simp [h0, W_idx]; simp [h1, W_idx]]

private lemma mayQ_odd_mul_cons_degree_eq_zero (t : ℕ) (I : List ℕ) :
    mayQ (2 * t + 1) * mayWord (multiIndexDegree I :: I) = 0 := by
  let d := multiIndexDegree I
  by_cases hlt : 2 * t + 1 < 2 * d
  · exact mayQ_mul_mayWord_eq_zero_of_lt (by rw [multiIndexDegree_cons]; omega)
  · rw [mayWord_cons, ← mul_assoc, mayQ_mul_mayQ_of_lt (by omega : 2 * d < 2 * t + 1),
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : kudoArakiCoeff (2 * t + 1) d j = 0
    · simp [hj]
    · have hrj := le_two_mul_of_kudoArakiCoeff_ne_zero hj
      rw [smul_mul_assoc, mul_assoc, ← mayWord_cons,
        mayQ_mul_mayWord_eq_zero_of_lt (by rw [multiIndexDegree_cons]; omega), smul_zero]

private lemma mayToFreeUnstableLinear_even_mul_cons_degree (t : ℕ) (I : List ℕ) :
    mayToFreeUnstableLinear (mayQ (2 * t) * mayWord (multiIndexDegree I :: I)) =
      mayToFreeUnstableLinear (mayQ t * mayWord I) ^ 2 := by
  let d := multiIndexDegree I
  rcases lt_trichotomy t d with hlt | rfl | hgt
  · rw [mayQ_mul_mayWord_eq_zero_of_lt (by rw [multiIndexDegree_cons]; omega),
      mayQ_mul_mayWord_eq_zero_of_lt hlt, map_zero, zero_pow (by decide)]
  · have h2d : 2 * d = multiIndexDegree (d :: I) := by rw [multiIndexDegree_cons]; omega
    rw [← mayWord_cons, ← mayWord_cons, h2d, mayToFreeUnstableLinear_cons_multiIndexDegree]
  · rw [mayWord_cons, ← mul_assoc, mayQ_mul_mayQ_of_lt (by omega : 2 * d < 2 * t), Finset.sum_mul,
      Finset.sum_eq_single t
        (fun j _ hne ↦ by
          by_cases hj : kudoArakiCoeff (2 * t) d j = 0
          · simp [hj]
          · have hrj := le_two_mul_of_kudoArakiCoeff_ne_zero hj
            rw [smul_mul_assoc, mul_assoc, ← mayWord_cons,
              mayQ_mul_mayWord_eq_zero_of_lt (by rw [multiIndexDegree_cons]; omega), smul_zero])
        (fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim),
      kudoArakiCoeff_of_le (le_refl _) (by omega), Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_smul, (by omega : 2 * t + d - t = t + d), mul_assoc, ← mayWord_cons,
      ← mayWord_cons]
    have htd : t + d = multiIndexDegree (t :: I) := by rw [multiIndexDegree_cons]
    rw [htd, mayToFreeUnstableLinear_cons_multiIndexDegree]

/-- **May's intertwining theorem**: `mayToFreeUnstableLinear` intertwines left multiplication by
`mayQ s` in $\mathcal{R}$ with `DyerLashofOps.dyerLashof s` on $\mathbb{P}_0$. -/
theorem mayToFreeUnstableLinear_mayQ_mul (s : ℕ) (x : DyerLashofAlgebra) :
    mayToFreeUnstableLinear (mayQ s * x) =
      DyerLashofOps.dyerLashof s (mayToFreeUnstableLinear x) := by
  have hbasis : ∀ (m : ℕ) (K : StrictlyAllowableGen) (s : ℕ),
      mayToFreeUnstableLinear (mayQ s * mayWord (doublingEquiv (m, K)).1) =
        DyerLashofOps.dyerLashof s (mayToFreeUnstableLinear (mayWord (doublingEquiv (m, K)).1)) :=
    fun m K ↦ by
      induction m with
      | zero =>
        intro s; have h0 : (doublingEquiv (0, K)).1 = K.1 := by simp
        rw [h0, mayToFreeUnstableLinear_gen, dyerLashof_mayFreeGen, mayFreeGenQ_def]
      | succ m ih =>
        intro s
        let W := (doublingEquiv (m, K)).1
        have hstep : (doublingEquiv (m + 1, K)).1 = multiIndexDegree W :: W := by
          change doublingPrefix (multiIndexDegree K.1) (m + 1) ++ K.1 = _
          rw [doublingPrefix_succ, List.cons_append]; congr 1
          exact (multiIndexDegree_doublingEquiv m K).symm
        rw [hstep, mayToFreeUnstableLinear_cons_multiIndexDegree]
        rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
        · rw [mayToFreeUnstableLinear_even_mul_cons_degree, DyerLashofOps.dyerLashof_two_mul_sq,
            ih t]
        · rw [mayQ_odd_mul_cons_degree_eq_zero, map_zero,
            DyerLashofOps.dyerLashof_two_mul_add_one_sq]
  have hrepr : (mayAlgebraBasis.repr x).sum (fun I c ↦ c • mayAlgebraBasis I) = x := by
    simpa [Finsupp.linearCombination_apply] using mayAlgebraBasis.linearCombination_repr x
  conv_lhs => rw [← hrepr]
  conv_rhs => rw [← hrepr]
  rw [Finsupp.sum, Finset.mul_sum, map_sum, map_sum, ← DyerLashofOps.dyerLashofLinear_apply,
    map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [mul_smul_comm, map_smul, map_smul, map_smul, DyerLashofOps.dyerLashofLinear_apply,
    mayAlgebraBasis_apply]
  congr 1; rw [← doublingEquiv.apply_symm_apply I]; exact hbasis _ _ s

/-- Word-level intertwining: `mayToFreeUnstableLinear (mayWord I * x) = dyerLashofWord I (...)`. -/
theorem mayToFreeUnstableLinear_mayWord_mul (I : List ℕ) (x : DyerLashofAlgebra) :
    mayToFreeUnstableLinear (mayWord I * x) = dyerLashofWord I (mayToFreeUnstableLinear x) := by
  induction I with
  | nil => simp
  | cons r I' ih =>
    rw [mayWord_cons, mul_assoc, mayToFreeUnstableLinear_mayQ_mul, ih, dyerLashofWord_cons_apply]

/-- Evaluating `dyerLashofWord I` on `mayFreeBasepoint` coincides with `mayToFreeUnstableLinear`. -/
theorem dyerLashofWord_mayFreeBasepoint (I : List ℕ) :
    dyerLashofWord I mayFreeBasepoint = mayToFreeUnstableLinear (mayWord I) := by
  rw [← mayToFreeUnstableLinear_one, ← mayToFreeUnstableLinear_mayWord_mul, mul_one]

/-- Acting by $Q^J$ ($J \in \mathcal{G}_0$) on the basepoint $X_{[]}$ yields the generator
$X_J \in \mathbb{P}_0$. -/
@[simp, grind =] theorem dyerLashofWord_strictlyAllowableGen_mayFreeBasepoint
    (J : StrictlyAllowableGen) : dyerLashofWord J.1 mayFreeBasepoint = mayFreeGen J := by
  rw [dyerLashofWord_mayFreeBasepoint, mayToFreeUnstableLinear_gen]

/-- Acting by $Q^{\Phi(m, J)}$ on the degree-$0$ basepoint $X_{[]} \in \mathbb{P}_0$ yields the
pure-power monomial $X_J^{2^m}$. -/
@[grind =] theorem dyerLashofWord_doublingEquiv_mayFreeBasepoint (m : ℕ)
    (J : StrictlyAllowableGen) :
    dyerLashofWord (doublingEquiv (m, J)).1 mayFreeBasepoint = mayFreeGen J ^ (2 ^ m) := by
  rw [dyerLashofWord_mayFreeBasepoint, mayToFreeUnstableLinear_doublingEquiv]

/-- `MayFreeUnstableAlgebra` is a Kudo–Araki Dyer–Lashof algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsKudoArakiAlgebraMayFreeUnstableAlgebra :
    IsKudoArakiAlgebra MayFreeUnstableAlgebra := by
  have hadj : Algebra.adjoin (ZMod 2) (Set.range mayFreeGen) = ⊤ := by
    rw [eq_top_iff]; rintro P -
    induction P using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => exact add_mem hp hq
    | mul_X p J hp => exact mul_mem hp (Algebra.subset_adjoin ⟨J, rfl⟩)
  refine isKudoArakiAlgebra_of_adjoin_eq_top (G := Set.range mayFreeGen)
    (fun _ ⟨J, h⟩ ↦ h ▸ ⟨mayFreeWeight J, mayFreeGen_mem_dlHomogeneous J⟩) ?_ hadj
  rintro _ ⟨J, rfl⟩; intro r s hrs
  rw [← mayToFreeUnstableLinear_gen J, ← mayToFreeUnstableLinear_mayQ_mul,
    ← mayToFreeUnstableLinear_mayQ_mul, ← mul_assoc, mayQ_mul_mayQ_of_lt hrs, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, map_smul, mul_assoc, mayToFreeUnstableLinear_mayQ_mul,
    mayToFreeUnstableLinear_mayQ_mul]

end MayFreeUnstableAlgebra

end AlgebraicTopology
