module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKMod.Steinberg
public import PaperLib.AlgebraicTopology.ChromaticHomotopy.NormResidue
public import Mathlib.FieldTheory.IsSepClosed

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mod-$m$ Milnor $K$-Theory Operations, Bockstein Exactness, and Real/Separably Closed Fields

Under standard Lean axioms, algebraic operations and explicit computations on
`PaperLib.MilnorKTheory.MilnorKGroupMod`:

1. **Mod-$m$ functoriality, graded multiplication, and Bockstein exactness**: pushforward
   `MilnorKGroupMod.map`, graded products `MilnorKGroup.mul` and `MilnorKGroupMod.mul`,
   degree-raising vanishing `subsingleton_milnorKGroupMod_of_le`, and exactness of the prime-power
   Bockstein sequence `exact_bocksteinIn_bocksteinOut`.
2. **Real and separably closed computations**: real sign map `realSignZMod2`, degree-$n$ sign
   product `realSignProd`, odd-modulus vanishing $K_n^{\mathrm{M}}(\mathbb{R})/m = 0$, even-modulus
   isomorphism $K_n^{\mathrm{M}}(\mathbb{R})/m \simeq_+ \mathbb{Z}/2\mathbb{Z}$
   (`milnorKGroupModRealEvenAddEquivZMod2`), and separably closed vanishing
   `subsingleton_milnorKGroupMod_of_isSepClosed`.

## Main declarations

- `MilnorKTheory.MilnorKGroupMod.map`, `MilnorKTheory.MilnorKGroupMod.map_mk`,
  `MilnorKTheory.MilnorKGroupMod.map_id`, `MilnorKTheory.MilnorKGroupMod.map_comp`,
  `MilnorKTheory.MilnorKGroup.mul`, `MilnorKTheory.MilnorKGroup.coe_mul`,
  `MilnorKTheory.MilnorKGroup.mul_symbol`, `MilnorKTheory.MilnorKGroupMod.mul`,
  `MilnorKTheory.MilnorKGroupMod.mul_mk`, `MilnorKTheory.subsingleton_milnorKGroupMod_of_le`,
  `MilnorKTheory.bocksteinIn`, `MilnorKTheory.bocksteinIn_def`, `MilnorKTheory.bocksteinIn_mk`,
  `MilnorKTheory.bocksteinOut`, `MilnorKTheory.bocksteinOut_def`, `MilnorKTheory.bocksteinOut_mk`,
  `MilnorKTheory.ker_bocksteinOut_eq_range`, `MilnorKTheory.exact_bocksteinIn_bocksteinOut`.
- `MilnorKTheory.realSignZMod2`, `MilnorKTheory.realSignZMod2_of_pos`,
  `MilnorKTheory.realSignZMod2_of_neg`, `MilnorKTheory.realSignZMod2_one`,
  `MilnorKTheory.realSignZMod2_neg_one`, `MilnorKTheory.realSignZMod2_mul`,
  `MilnorKTheory.realSignProd`, `MilnorKTheory.realSignProd_def`,
  `MilnorKTheory.realSignProd_neg_one`, `MilnorKTheory.isMultilinearSteinbergMap_realSignProd`,
  `MilnorKTheory.subsingleton_milnorKGroupMod_real_of_odd`,
  `MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2`,
  `MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2_mk_symbol`,
  `MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2_mk_neg_one`,
  `MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2_symm_one`,
  `MilnorKTheory.subsingleton_milnorKGroupMod_of_isSepClosed`.
-/

public section

namespace MilnorKTheory
open PaperLib.MilnorKTheory

/-! ### Mod-$m$ Functoriality, Graded Multiplication, Vanishing, and Bockstein Exactness -/

section ModMOperations

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial pushforward $K_n^{\mathrm{M}}(R)/m \to_+ K_n^{\mathrm{M}}(S)/m$ induced by a ring
homomorphism $\varphi : R \to S$. -/
noncomputable def MilnorKGroupMod.map (φ : R →+* S) (n m : ℕ) :
    MilnorKGroupMod R n m →+ MilnorKGroupMod S n m :=
  QuotientAddGroup.map (nsmulSubgroup R n m) (nsmulSubgroup S n m) (MilnorKGroup.map n φ) fun x hx ↦
    by
      rw [AddSubgroup.mem_comap, mem_nsmulSubgroup_iff]
      obtain ⟨y, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hx
      exact ⟨MilnorKGroup.map n φ y, (map_nsmul _ _ _).symm⟩

/-- Evaluation of `MilnorKGroupMod.map φ n m` on the mod-$m$ class of $x \in K_n^{\mathrm{M}}(R)$
agrees with reducing `MilnorKGroup.map n φ x` modulo $m$. -/
@[simp, grind =] theorem MilnorKGroupMod.map_mk (φ : R →+* S) (n m : ℕ) (x : MilnorKGroup R n) :
    MilnorKGroupMod.map φ n m (toMilnorKGroupMod R n m x) =
      toMilnorKGroupMod S n m (MilnorKGroup.map n φ x) := by
  rw [toMilnorKGroupMod_eq_mk, toMilnorKGroupMod_eq_mk]
  exact QuotientAddGroup.map_mk _ _ _ _ x

/-- Identity functoriality of `MilnorKGroupMod.map`. -/
@[simp, grind =] theorem MilnorKGroupMod.map_id (n m : ℕ) :
    MilnorKGroupMod.map (RingHom.id R) n m = AddMonoidHom.id (MilnorKGroupMod R n m) :=
  AddMonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective R n m q
    simp

/-- Composition functoriality of `MilnorKGroupMod.map`. -/
@[simp, grind =] theorem MilnorKGroupMod.map_comp (ψ : S →+* T) (φ : R →+* S) (n m : ℕ) :
    MilnorKGroupMod.map (ψ.comp φ) n m =
      (MilnorKGroupMod.map ψ n m).comp (MilnorKGroupMod.map φ n m) :=
  AddMonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective R n m q
    simp

/-- Graded bilinear product $K_p^{\mathrm{M}}(R) \to_+ K_q^{\mathrm{M}}(R) \to_+
K_{p+q}^{\mathrm{M}}(R)$ induced by multiplication in `MilnorKTheory.MilnorKAlgebra`. -/
noncomputable def MilnorKGroup.mul {p q : ℕ} :
    MilnorKGroup R p →+ MilnorKGroup R q →+ MilnorKGroup R (p + q) where
  toFun x :=
    { toFun y := ⟨x.1 * y.1, SetLike.GradedMul.mul_mem x.2 y.2⟩
      map_zero' := by ext; simp
      map_add' y₁ y₂ := by ext; simp [mul_add] }
  map_zero' := by ext y; simp
  map_add' x₁ x₂ := by ext y; simp [add_mul]

/-- Coercion of `MilnorKGroup.mul x y` to $K_*^{\mathrm{M}}(R)$ equals the algebra product
$(x : K_*^{\mathrm{M}}(R)) \cdot y$. -/
@[simp, grind =] theorem MilnorKGroup.coe_mul {p q : ℕ} (x : MilnorKGroup R p)
    (y : MilnorKGroup R q) :
    (MilnorKGroup.mul x y : MilnorKAlgebra R) = (x : MilnorKAlgebra R) * y := by rfl

/-- The graded product of symbols $\{u_0, \dots, u_{p-1}\}$ and $\{v_0, \dots, v_{q-1}\}$ is the
concatenated symbol `symbol (Fin.append u v)`. -/
@[simp, grind =] theorem MilnorKGroup.mul_symbol {p q : ℕ} (u : Fin p → Rˣ) (v : Fin q → Rˣ) :
    MilnorKGroup.mul (symbol u) (symbol v) = symbol (Fin.append u v) := by
  ext
  simp only [coe_mul, coe_symbol, ← List.prod_append]
  congr 1
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  have hk' : k < p + q := by simpa only [List.length_append, List.length_ofFn] using hk₁
  rw [List.getElem_ofFn]
  by_cases hkp : k < p
  · have hcast : (⟨k, hk'⟩ : Fin (p + q)) = Fin.castAdd q ⟨k, hkp⟩ := rfl
    rw [hcast, Fin.append_left,
      List.getElem_append_left (by simpa only [List.length_ofFn] using hkp), List.getElem_ofFn]
  · have hge : p ≤ k := Nat.le_of_not_lt hkp
    have hnat : (⟨k, hk'⟩ : Fin (p + q)) = Fin.natAdd p ⟨k - p, by omega⟩ :=
      Fin.ext (Nat.add_sub_of_le hge).symm
    rw [hnat, Fin.append_right,
      List.getElem_append_right (by simpa only [List.length_ofFn] using hge)]
    simp only [List.length_ofFn, List.getElem_ofFn]

private noncomputable def milnorKGroupModMulRight {p q m : ℕ} (x : MilnorKGroup R p) :
    MilnorKGroupMod R q m →+ MilnorKGroupMod R (p + q) m :=
  QuotientAddGroup.lift (nsmulSubgroup R q m)
    ((toMilnorKGroupMod R (p + q) m).comp (MilnorKGroup.mul x)) fun y hy ↦ by
      obtain ⟨z, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hy
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, map_nsmul, toMilnorKGroupMod_nsmul]

private theorem milnorKGroupModMulRight_mk {p q m : ℕ} (x : MilnorKGroup R p)
    (y : MilnorKGroup R q) :
    milnorKGroupModMulRight x (toMilnorKGroupMod R q m y) =
      toMilnorKGroupMod R (p + q) m (MilnorKGroup.mul x y) := by
  rw [toMilnorKGroupMod_eq_mk]; rfl

/-- Graded bilinear product $K_p^{\mathrm{M}}(R)/m \to_+ K_q^{\mathrm{M}}(R)/m \to_+
K_{p+q}^{\mathrm{M}}(R)/m$ descended from `MilnorKTheory.MilnorKGroup.mul`. -/
noncomputable def MilnorKGroupMod.mul {p q m : ℕ} :
    MilnorKGroupMod R p m →+ MilnorKGroupMod R q m →+ MilnorKGroupMod R (p + q) m :=
  QuotientAddGroup.lift (nsmulSubgroup R p m)
    (AddMonoidHom.mk' (milnorKGroupModMulRight (R := R) (p := p) (q := q) (m := m))
      fun x₁ x₂ ↦ AddMonoidHom.ext fun qy ↦ by
        obtain ⟨y, rfl⟩ := toMilnorKGroupMod_surjective R q m qy
        simp only [AddMonoidHom.add_apply, milnorKGroupModMulRight_mk, map_add])
    fun x hx ↦ by
      obtain ⟨z, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hx
      rw [AddMonoidHom.mem_ker]
      refine AddMonoidHom.ext fun qy ↦ ?_
      obtain ⟨y, rfl⟩ := toMilnorKGroupMod_surjective R q m qy
      simp only [AddMonoidHom.mk'_apply, milnorKGroupModMulRight_mk, map_nsmul,
        AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply]
      rw [← map_nsmul, toMilnorKGroupMod_nsmul]

/-- Evaluation of `MilnorKGroupMod.mul` on mod-$m$ classes agrees with reducing
`MilnorKGroup.mul x y` modulo $m$. -/
@[simp, grind =] theorem MilnorKGroupMod.mul_mk {p q m : ℕ} (x : MilnorKGroup R p)
    (y : MilnorKGroup R q) :
    MilnorKGroupMod.mul (toMilnorKGroupMod R p m x) (toMilnorKGroupMod R q m y) =
      toMilnorKGroupMod R (p + q) m (MilnorKGroup.mul x y) := by
  rw [toMilnorKGroupMod_eq_mk]
  exact milnorKGroupModMulRight_mk x y

/-- **Degree-raising vanishing for mod-$m$ Milnor $K$-theory**: if $K_d^{\mathrm{M}}(R)/m = 0$
and $d \le q$, then $K_q^{\mathrm{M}}(R)/m = 0$. -/
theorem subsingleton_milnorKGroupMod_of_le {d q m : ℕ} (hdq : d ≤ q)
    [Subsingleton (MilnorKGroupMod R d m)] :
    Subsingleton (MilnorKGroupMod R q m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdq
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective R (d + r) m z
  refine DFunLike.congr_fun
    (hom_ext_symbol (f := toMilnorKGroupMod R (d + r) m) (g := 0) fun u ↦ ?_) x
  let u₁ : Fin d → Rˣ := fun i ↦ u (Fin.castAdd r i)
  let u₂ : Fin r → Rˣ := fun j ↦ u (Fin.natAdd d j)
  have hu : u = Fin.append u₁ u₂ :=
    funext fun k ↦ Fin.addCases (fun i ↦ (Fin.append_left u₁ u₂ i).symm)
      (fun j ↦ (Fin.append_right u₁ u₂ j).symm) k
  rw [hu, ← MilnorKGroup.mul_symbol, ← MilnorKGroupMod.mul_mk,
    Subsingleton.elim (toMilnorKGroupMod R d m (symbol u₁)) 0, map_zero, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply]

variable (R)

/-- Prime-power Bockstein inclusion $K_n^{\mathrm{M}}(R)/\ell \to_+
K_n^{\mathrm{M}}(R)/\ell^{r+1}$ given by multiplication by $\ell^r$. -/
noncomputable def bocksteinIn (n ℓ r : ℕ) :
    MilnorKGroupMod R n ℓ →+ MilnorKGroupMod R n (ℓ ^ (r + 1)) :=
  QuotientAddGroup.lift (nsmulSubgroup R n ℓ)
    ((toMilnorKGroupMod R n (ℓ ^ (r + 1))).comp (nsmulAddMonoidHom (ℓ ^ r))) fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, smul_smul,
        ← pow_succ, toMilnorKGroupMod_nsmul]

/-- Unfolding lemma for `MilnorKTheory.bocksteinIn` as a quotient lift of multiplication by
$\ell^r$. -/
theorem bocksteinIn_def (n ℓ r : ℕ) :
    bocksteinIn R n ℓ r =
      QuotientAddGroup.lift (nsmulSubgroup R n ℓ)
        ((toMilnorKGroupMod R n (ℓ ^ (r + 1))).comp (nsmulAddMonoidHom (ℓ ^ r)))
        (fun x hx ↦ by
          obtain ⟨y, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hx
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, smul_smul,
            ← pow_succ, toMilnorKGroupMod_nsmul]) := by
  rfl

/-- Evaluation of `bocksteinIn` on quotient classes. -/
theorem bocksteinIn_mk (n ℓ r : ℕ) (x : MilnorKGroup R n) :
    bocksteinIn R n ℓ r (toMilnorKGroupMod R n ℓ x) =
      toMilnorKGroupMod R n (ℓ ^ (r + 1)) ((ℓ ^ r) • x) := by
  rw [toMilnorKGroupMod_eq_mk]; rfl

/-- Prime-power Bockstein reduction $K_n^{\mathrm{M}}(R)/\ell^{r+1} \to_+
K_n^{\mathrm{M}}(R)/\ell^r$. -/
noncomputable def bocksteinOut (n ℓ r : ℕ) :
    MilnorKGroupMod R n (ℓ ^ (r + 1)) →+ MilnorKGroupMod R n (ℓ ^ r) :=
  QuotientAddGroup.lift (nsmulSubgroup R n (ℓ ^ (r + 1))) (toMilnorKGroupMod R n (ℓ ^ r))
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hx
      rw [AddMonoidHom.mem_ker, pow_succ, mul_comm, mul_nsmul, toMilnorKGroupMod_nsmul]

/-- Unfolding lemma for `MilnorKTheory.bocksteinOut` as the quotient reduction from modulo
$\ell^{r+1}$ to modulo $\ell^r$. -/
theorem bocksteinOut_def (n ℓ r : ℕ) :
    bocksteinOut R n ℓ r =
      QuotientAddGroup.lift (nsmulSubgroup R n (ℓ ^ (r + 1))) (toMilnorKGroupMod R n (ℓ ^ r))
        (fun x hx ↦ by
          obtain ⟨y, rfl⟩ := (mem_nsmulSubgroup_iff R).mp hx
          rw [AddMonoidHom.mem_ker, pow_succ, mul_comm, mul_nsmul, toMilnorKGroupMod_nsmul]) := by
  rfl

/-- Evaluation of `bocksteinOut` on quotient classes reduces a mod-$\ell^{r+1}$ class modulo
$\ell^r$. -/
@[simp, grind =] theorem bocksteinOut_mk (n ℓ r : ℕ) (x : MilnorKGroup R n) :
    bocksteinOut R n ℓ r (toMilnorKGroupMod R n (ℓ ^ (r + 1)) x) =
      toMilnorKGroupMod R n (ℓ ^ r) x := by
  rw [toMilnorKGroupMod_eq_mk]; rfl

/-- Kernel-range exactness of the prime-power Bockstein sequence on $K_n^{\mathrm{M}}(R)$. -/
theorem ker_bocksteinOut_eq_range (n ℓ r : ℕ) :
    (bocksteinOut R n ℓ r).ker = (bocksteinIn R n ℓ r).range := by
  ext q
  obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective R n (ℓ ^ (r + 1)) q
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, bocksteinOut_mk,
    toMilnorKGroupMod_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨toMilnorKGroupMod R n ℓ y, bocksteinIn_mk R n ℓ r y⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := toMilnorKGroupMod_surjective R n ℓ z
    rw [bocksteinIn_mk, ← sub_eq_zero, ← map_sub, toMilnorKGroupMod_eq_zero_iff] at hz
    obtain ⟨w, hw⟩ := hz
    refine ⟨y - ℓ • w, ?_⟩
    rw [smul_sub, smul_smul, ← pow_succ, hw, sub_sub_cancel]

/-- Exactness `Function.Exact (bocksteinIn R n ℓ r) (bocksteinOut R n ℓ r)` of the prime-power
Bockstein sequence $K_n^{\mathrm{M}}(R)/\ell \xrightarrow{\ell^r} K_n^{\mathrm{M}}(R)/\ell^{r+1}
\to K_n^{\mathrm{M}}(R)/\ell^r$. -/
theorem exact_bocksteinIn_bocksteinOut (n ℓ r : ℕ) :
    Function.Exact (bocksteinIn R n ℓ r) (bocksteinOut R n ℓ r) := fun q ↦ by
  have h := SetLike.ext_iff.mp (ker_bocksteinOut_eq_range R n ℓ r) q
  simpa only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, Set.mem_range] using h

end ModMOperations

/-! ### Real and Separably Closed Mod-$m$ Milnor $K$-Theory -/

section RealAndSepClosed

/-- Real sign homomorphism $\mathrm{sgn} : \mathbb{R}^\times \to \mathbb{Z}/2\mathbb{Z}$ sending
positive units to $0$ and negative units to $1$. -/
noncomputable def realSignZMod2 (u : ℝˣ) : ZMod 2 := by
  classical exact if 0 < (u : ℝ) then 0 else 1

/-- The real sign map sends positive units to $0 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem realSignZMod2_of_pos {u : ℝˣ} (hu : 0 < (u : ℝ)) : realSignZMod2 u = 0 := by
  classical simp [realSignZMod2, hu]

/-- The real sign map sends negative units to $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem realSignZMod2_of_neg {u : ℝˣ} (hu : (u : ℝ) < 0) : realSignZMod2 u = 1 := by
  classical simp [realSignZMod2, not_lt.mpr hu.le]

/-- The real sign map sends $1 \in \mathbb{R}^\times$ to $0 \in \mathbb{Z}/2\mathbb{Z}$. -/
@[simp, grind =] theorem realSignZMod2_one : realSignZMod2 1 = 0 :=
  realSignZMod2_of_pos (by norm_num)

/-- The real sign map sends $-1 \in \mathbb{R}^\times$ to $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
@[simp, grind =] theorem realSignZMod2_neg_one : realSignZMod2 (-1) = 1 :=
  realSignZMod2_of_neg (by norm_num)

/-- Multiplicativity of the real sign map: $\mathrm{sgn}(ab) = \mathrm{sgn}(a) + \mathrm{sgn}(b)$
in $\mathbb{Z}/2\mathbb{Z}$. -/
@[simp, grind =] theorem realSignZMod2_mul (a b : ℝˣ) :
    realSignZMod2 (a * b) = realSignZMod2 a + realSignZMod2 b := by
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
    rcases lt_or_gt_of_ne b.ne_zero with hb | hb
  · rw [realSignZMod2_of_neg ha, realSignZMod2_of_neg hb,
      realSignZMod2_of_pos (mul_pos_of_neg_of_neg ha hb)]; decide
  · rw [realSignZMod2_of_neg ha, realSignZMod2_of_pos hb,
      realSignZMod2_of_neg (mul_neg_of_neg_of_pos ha hb), add_zero]
  · rw [realSignZMod2_of_pos ha, realSignZMod2_of_neg hb,
      realSignZMod2_of_neg (mul_neg_of_pos_of_neg ha hb), zero_add]
  · rw [realSignZMod2_of_pos ha, realSignZMod2_of_pos hb,
      realSignZMod2_of_pos (mul_pos ha hb), add_zero]

private theorem realSignZMod2_mul_eq_zero_of_add_eq_one {a b : ℝˣ} (hab : (a : ℝ) + (b : ℝ) = 1) :
    realSignZMod2 a * realSignZMod2 b = 0 := by
  by_cases ha : 0 < (a : ℝ)
  · rw [realSignZMod2_of_pos ha, zero_mul]
  · rw [realSignZMod2_of_pos (by linarith : 0 < (b : ℝ)), mul_zero]

/-- Degree-$n$ real sign product $(u_0, \dots, u_{n-1}) \mapsto \prod_i \mathrm{sgn}(u_i) \in
\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def realSignProd (n : ℕ) (u : Fin n → ℝˣ) : ZMod 2 :=
  ∏ i : Fin n, realSignZMod2 (u i)

/-- Unfolding lemma for `MilnorKTheory.realSignProd`. -/
theorem realSignProd_def (n : ℕ) (u : Fin n → ℝˣ) :
    realSignProd n u = ∏ i : Fin n, realSignZMod2 (u i) := by
  rfl

/-- The degree-$n$ real sign product evaluates to $1 \in \mathbb{Z}/2\mathbb{Z}$ on the constant
tuple $(-1, \dots, -1)$. -/
@[simp, grind =] theorem realSignProd_neg_one (n : ℕ) :
    realSignProd n (fun _ ↦ (-1 : ℝˣ)) = 1 := by
  simp [realSignProd_def]

/-- `MilnorKTheory.realSignProd n` is a degree-$n$ multilinear Steinberg map. -/
theorem isMultilinearSteinbergMap_realSignProd (n : ℕ) :
    IsMultilinearSteinbergMap (realSignProd n) := by
  rw [isMultilinearSteinbergMap_iff]
  refine ⟨fun u i a b ↦ ?_, fun u j hj hpair ↦ ?_⟩
  · classical
    rw [realSignProd_def, realSignProd_def, realSignProd_def,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have heq (x : ℝˣ) :
        ∏ k ∈ Finset.univ.erase i, realSignZMod2 (Function.update u i x k) =
          ∏ k ∈ Finset.univ.erase i, realSignZMod2 (u k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [heq (a * b), heq a, heq b, Function.update_self, Function.update_self,
      Function.update_self, realSignZMod2_mul, mul_add]
  · classical
    rw [realSignProd_def]
    let i₀ : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
    let i₁ : Fin n := ⟨j + 1, hj⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
      ← mul_assoc, realSignZMod2_mul_eq_zero_of_add_eq_one hpair, zero_mul]

private theorem exists_real_unit_pow_eq_of_pos {m : ℕ} (hm : 1 ≤ m) {u : ℝˣ}
    (hu : 0 < (u : ℝ)) : ∃ v : ℝˣ, v ^ m = u := by
  let r : ℝ := (u : ℝ) ^ ((m : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hu _
  have hrpow : r ^ m = (u : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  exact ⟨Units.mk0 r hr.ne', Units.ext (by simp [hrpow])⟩

private theorem symbol₁_pow_eq_nsmul {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    symbol₁ (u ^ m) = m • symbol₁ u := by
  ext; rw [coe_symbol₁, ofUnit_pow, AddSubmonoidClass.coe_nsmul, coe_symbol₁]

/-- For odd $m$ and positive degree $n \ge 1$, $K_n^{\mathrm{M}}(\mathbb{R})/m = 0$. -/
theorem subsingleton_milnorKGroupMod_real_of_odd {m n : ℕ} (hm : Odd m) (hn : 1 ≤ n) :
    Subsingleton (MilnorKGroupMod ℝ n m) := by
  have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
  have : Subsingleton (MilnorKGroupMod ℝ 1 m) := (subsingleton_iff_forall_eq 0).mpr fun q ↦ by
    obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective ℝ 1 m q
    obtain ⟨u, rfl⟩ := (degreeOneAddEquiv ℝ).surjective x
    rw [degreeOneAddEquiv_apply, toMilnorKGroupMod_eq_zero_iff]
    by_cases hu : 0 < ((Additive.toMul u : ℝˣ) : ℝ)
    · obtain ⟨v, hv⟩ := exists_real_unit_pow_eq_of_pos hm1 hu
      exact ⟨symbol₁ v, by rw [← symbol₁_pow_eq_nsmul, hv]⟩
    · have hneg : 0 < ((-Additive.toMul u : ℝˣ) : ℝ) :=
        neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hu) (Additive.toMul u).ne_zero)
      obtain ⟨v, hv⟩ := exists_real_unit_pow_eq_of_pos hm1 hneg
      exact ⟨symbol₁ (-v), by rw [← symbol₁_pow_eq_nsmul, hm.neg_pow, hv, neg_neg]⟩
  exact subsingleton_milnorKGroupMod_of_le hn

private theorem zmod2_eq_zero_or_one (d : ZMod 2) : d = 0 ∨ d = 1 := by
  fin_cases d
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem even_nsmul_zmod2 {m : ℕ} (hm : Even m) (d : ZMod 2) : m • d = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rw [← two_mul, mul_nsmul]
  rcases zmod2_eq_zero_or_one d with rfl | rfl
  · simp
  · rw [show 2 • (1 : ZMod 2) = 0 by decide, smul_zero]

private theorem real_mk_symbol_eq_zero_of_exists_pos {m n : ℕ} (hm : 1 ≤ m) {u : Fin n → ℝˣ}
    {i : Fin n} (hi : 0 < (u i : ℝ)) :
    toMilnorKGroupMod ℝ n m (symbol u) = 0 := by
  obtain ⟨v, hv⟩ := exists_real_unit_pow_eq_of_pos hm hi
  have hup : u = Function.update u i (v ^ m) :=
    funext fun j ↦ by by_cases hj : j = i <;> simp [hj, hv]
  rw [hup, symbol_update_pow, toMilnorKGroupMod_nsmul]

private theorem real_mk_symbol_eq_neg_one_of_forall_neg {m n : ℕ} (hm : 1 ≤ m) :
    ∀ {k : ℕ}, k ≤ n → ∀ u : Fin n → ℝˣ,
      (∀ j : Fin n, (u j : ℝ) < 0) → (∀ j : Fin n, k ≤ j.1 → u j = -1) →
      toMilnorKGroupMod ℝ n m (symbol u) =
        toMilnorKGroupMod ℝ n m (symbol fun _ ↦ (-1 : ℝˣ))
  | 0, _, u, _, hall => by
    rw [show u = fun _ ↦ -1 from funext fun j ↦ hall j (Nat.zero_le _)]
  | k + 1, hk, u, hneg, hall => by
    let idx : Fin n := ⟨k, hk⟩
    have hdec : u idx = (-1 : ℝˣ) * (-u idx) := by ext; simp
    have hup : u = Function.update u idx ((-1 : ℝˣ) * (-u idx)) :=
      funext fun j ↦ by by_cases hj : j = idx <;> simp [hj, ← hdec]
    have hpos : 0 < ((Function.update u idx (-u idx) idx : ℝˣ) : ℝ) := by
      simpa [idx] using neg_pos.mpr (hneg idx)
    have hzero : toMilnorKGroupMod ℝ n m (symbol (Function.update u idx (-u idx))) = 0 :=
      real_mk_symbol_eq_zero_of_exists_pos hm hpos
    rw [hup, symbol_update_mul, map_add, hzero, add_zero]
    refine real_mk_symbol_eq_neg_one_of_forall_neg hm (Nat.le_of_succ_le hk) _
      (fun j ↦ by by_cases hji : j = idx <;> simp [hji, hneg j]) fun j hj ↦ ?_
    by_cases hji : j = idx
    · simp [hji]
    · have hjne : j.1 ≠ k := fun h ↦ hji (Fin.ext h)
      simp [hji, hall j (by omega)]

private theorem two_nsmul_symbol_neg_one {n : ℕ} (hn : 1 ≤ n) :
    2 • symbol (fun _ : Fin n ↦ (-1 : ℝˣ)) = 0 := by
  let idx : Fin n := ⟨0, hn⟩
  have h1 : (fun _ : Fin n ↦ (-1 : ℝˣ)) =
      Function.update (fun _ : Fin n ↦ (-1 : ℝˣ)) idx (-1) :=
    funext fun j ↦ by by_cases hj : j = idx <;> simp [hj]
  rw [two_nsmul, h1, ← symbol_update_mul, show (-1 : ℝˣ) * -1 = 1 by ext; simp, symbol_update_one]

private noncomputable def realMilnorKModEvenToZMod {m : ℕ} (heven : Even m) (n : ℕ) :
    MilnorKGroupMod ℝ n m →+ ZMod 2 :=
  QuotientAddGroup.lift (nsmulSubgroup ℝ n m)
    (isMultilinearSteinbergMap_realSignProd n).liftMilnorK fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (mem_nsmulSubgroup_iff ℝ).mp hx
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact even_nsmul_zmod2 heven _

private theorem realMilnorKModEvenToZMod_mk_symbol {m : ℕ} (heven : Even m) (n : ℕ)
    (u : Fin n → ℝˣ) :
    realMilnorKModEvenToZMod heven n (toMilnorKGroupMod ℝ n m (symbol u)) =
      realSignProd n u := by
  rw [toMilnorKGroupMod_eq_mk]
  exact (isMultilinearSteinbergMap_realSignProd n).liftMilnorK_symbol u

private noncomputable def zmodTwoToRealMilnorKMod (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ZMod 2 →+ MilnorKGroupMod ℝ n m where
  toFun d := d.val • toMilnorKGroupMod ℝ n m (symbol fun _ : Fin n ↦ (-1 : ℝˣ))
  map_zero' := by simp
  map_add' a b := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp only [add_zero, zero_add, ZMod.val_zero, zero_nsmul, ZMod.val_one, one_nsmul]
    rw [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, zero_nsmul, ← two_nsmul,
      ← map_nsmul, two_nsmul_symbol_neg_one hn, map_zero]

/-- Canonical additive equivalence $K_n^{\mathrm{M}}(\mathbb{R})/m \simeq_+ \mathbb{Z}/2\mathbb{Z}$
for even $m \ge 1$ and positive degree $n \ge 1$, sending $\{-1, \dots, -1\} \bmod m \mapsto 1$. -/
noncomputable def milnorKGroupModRealEvenAddEquivZMod2 {m n : ℕ} (heven : Even m) (hm : 1 ≤ m)
    (hn : 1 ≤ n) : MilnorKGroupMod ℝ n m ≃+ ZMod 2 where
  toFun := realMilnorKModEvenToZMod heven n
  invFun := zmodTwoToRealMilnorKMod m hn
  left_inv q := by
    obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective ℝ n m q
    refine DFunLike.congr_fun
      (hom_ext_symbol
        (f := (zmodTwoToRealMilnorKMod m hn).comp
          ((realMilnorKModEvenToZMod heven n).comp (toMilnorKGroupMod ℝ n m)))
        (g := toMilnorKGroupMod ℝ n m) fun u ↦ ?_) x
    simp only [AddMonoidHom.comp_apply]
    by_cases hpos : ∃ i : Fin n, 0 < (u i : ℝ)
    · obtain ⟨i, hi⟩ := hpos
      rw [real_mk_symbol_eq_zero_of_exists_pos hm hi, map_zero, map_zero]
    · push Not at hpos
      have hneg := real_mk_symbol_eq_neg_one_of_forall_neg hm le_rfl u
        (fun j ↦ lt_of_le_of_ne (hpos j) (u j).ne_zero)
        (fun j hj ↦ absurd hj (not_le_of_gt j.2))
      rw [hneg, realMilnorKModEvenToZMod_mk_symbol, realSignProd_neg_one]
      simp [zmodTwoToRealMilnorKMod, ZMod.val_one]
  right_inv d := by
    rcases zmod2_eq_zero_or_one d with rfl | rfl
    · simp
    · change realMilnorKModEvenToZMod heven n
        ((1 : ZMod 2).val • toMilnorKGroupMod ℝ n m (symbol fun _ : Fin n ↦ (-1 : ℝˣ))) = 1
      rw [ZMod.val_one, one_nsmul, realMilnorKModEvenToZMod_mk_symbol, realSignProd_neg_one]
  map_add' := map_add _

/-- Evaluation of `milnorKGroupModRealEvenAddEquivZMod2` on a mod-$m$ symbol class
$\{u_0, \dots, u_{n-1}\} \bmod m$ recovers `realSignProd n u`. -/
@[simp, grind =] theorem milnorKGroupModRealEvenAddEquivZMod2_mk_symbol {m n : ℕ}
    (heven : Even m) (hm : 1 ≤ m) (hn : 1 ≤ n) (u : Fin n → ℝˣ) :
    milnorKGroupModRealEvenAddEquivZMod2 heven hm hn (toMilnorKGroupMod ℝ n m (symbol u)) =
      realSignProd n u :=
  realMilnorKModEvenToZMod_mk_symbol heven n u

/-- Evaluation of `milnorKGroupModRealEvenAddEquivZMod2` on $\{-1, \dots, -1\}$. -/
theorem milnorKGroupModRealEvenAddEquivZMod2_mk_neg_one {m n : ℕ}
    (heven : Even m) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    milnorKGroupModRealEvenAddEquivZMod2 heven hm hn
        (toMilnorKGroupMod ℝ n m (symbol fun _ : Fin n ↦ (-1 : ℝˣ))) = 1 := by
  rw [milnorKGroupModRealEvenAddEquivZMod2_mk_symbol, realSignProd_neg_one]

/-- The inverse of `milnorKGroupModRealEvenAddEquivZMod2` sends $1 \in \mathbb{Z}/2\mathbb{Z}$ to
the mod-$m$ class of $\{-1, \dots, -1\}$. -/
@[simp, grind =] theorem milnorKGroupModRealEvenAddEquivZMod2_symm_one {m n : ℕ}
    (heven : Even m) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (milnorKGroupModRealEvenAddEquivZMod2 heven hm hn).symm 1 =
      toMilnorKGroupMod ℝ n m (symbol fun _ : Fin n ↦ (-1 : ℝˣ)) := by
  apply (milnorKGroupModRealEvenAddEquivZMod2 heven hm hn).injective
  rw [AddEquiv.apply_symm_apply, milnorKGroupModRealEvenAddEquivZMod2_mk_neg_one]

/-- Over a separably closed field $F$, $K_n^{\mathrm{M}}(F)/m = 0$ whenever $m$ is invertible in
$F$ and $n \ge 1$. -/
theorem subsingleton_milnorKGroupMod_of_isSepClosed {F : Type*} [Field F] [IsSepClosed F]
    {m n : ℕ} (hm : IsUnit (m : F)) (hn : 1 ≤ n) :
    Subsingleton (MilnorKGroupMod F n m) := by
  have : NeZero (m : F) := ⟨hm.ne_zero⟩
  have hm0 : m ≠ 0 := fun h ↦ hm.ne_zero (by rw [h, Nat.cast_zero])
  have : Subsingleton (MilnorKGroupMod F 1 m) := (subsingleton_iff_forall_eq 0).mpr fun q ↦ by
    obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective F 1 m q
    obtain ⟨u, rfl⟩ := (degreeOneAddEquiv F).surjective x
    rw [degreeOneAddEquiv_apply, toMilnorKGroupMod_eq_zero_iff]
    obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq ((Additive.toMul u : Fˣ) : F) m
    have hz0 : z ≠ 0 := fun h0 ↦ (Additive.toMul u).ne_zero (by rw [← hz, h0, zero_pow hm0])
    refine ⟨symbol₁ (Units.mk0 z hz0), ?_⟩
    rw [← symbol₁_pow_eq_nsmul]
    congr 1; exact Units.ext (by simpa using hz)
  exact subsingleton_milnorKGroupMod_of_le hn

end RealAndSepClosed

end MilnorKTheory
