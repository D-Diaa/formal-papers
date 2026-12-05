module

public import PaperLib.KnotTheory.Hyperbolic.Riley
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Two-Bridge Knot Groups, Riley Palindromic Symmetry, and $\mathrm{SL}_2$ Character Varieties

Schubert two-bridge knot group presentation $G(q, p) = \langle a, b \mid w a = b w \rangle$ with
Schubert exponents $\varepsilon_i = (-1)^{\lfloor i q / p \rfloor}$, palindromic symmetry
$\varepsilon_{p - i} = \varepsilon_i$, Riley's involution matrix $J(u)$ and palindromic matrix
relation $J(u) W^{-1} = W J(u)$, the Riley polynomial criterion
$W G(m) = H(m, u) W \iff \phi_{q,p}(m, u) = 0$ and trace hook
$\mathrm{tr}(J(u) W G(m)) = -u \, \phi_{q,p}(m, u)$, $\mathrm{SL}_2(F)$ character coordinates
$(x, y) = (\chi_\rho(a), \chi_\rho(a b^{-1}))$, conjugation of irreducible representations to
Riley normal form over algebraically closed fields, reducible locus characterization $y = 2$, and
the complete and irreducible character varieties of the trefoil group $G(1, 3)$.

## Main declarations

- **Two-bridge group**: `TwoBridgeGroup`, `schubertExp`, `schubertLetter`, `schubertWord`,
  `schubertWordRev`, `schubertRel`, `mk`, `genA`, `genB`, `meridian`, `schubertEpsilon`,
  `longitude`, `rel_eq`, `lift`, `hom_ext`, `genA_conjugate_genB`, `trefoil_braid_rel`,
  `instNontrivial`.
- **Palindromic Riley symmetry**: `schubertExp_symm`, `rileyPolyEval`, `J`, `J_mul_rileyG_inv`,
  `J_mul_rileyH_inv`, `J_mul_rileyG`, `J_mul_rileyH`, `J_mul_schubertWord_inv`,
  `schubertWord_entry_10`, `riley_rel_iff`, `trace_J_mul_schubertWord_mul_rileyG`,
  `rileyPolyEval_one_three`, `rileyRep`.
- **$\mathrm{SL}_2$ character varieties**: `sl2Char`, `twoBridgeCharCoords`,
  `twoBridgeCharCoords_conj`, `twoBridgeCharCoords_riley`, `isReducibleSL2Rep_twoBridgeGroup_iff`,
  `twoBridgeCharCoords_of_isReducible`, `exists_conj_riley_of_not_isReducible`,
  `mem_trefoilCharVariety_iff`, `mem_trefoilIrredCharVariety_iff`,
  `isReducibleSL2Rep_trivialRep`, `trefoilParabolicRep`,
  `not_isReducibleSL2Rep_trefoilParabolicRep`.
-/

public section

open PaperLib.KnotTheory
open scoped MatrixGroups

namespace KnotTheory

namespace TwoBridge

/-! ### Schubert Words and Two-Bridge Knot Groups -/

/-- The $i$-th Schubert sign exponent $\varepsilon_i(q, p) = (-1)^{\lfloor i q / p \rfloor}$. -/
def schubertExp (q p i : ℕ) : ℤ := (-1 : ℤ) ^ ((i * q) / p)

lemma schubertExp_def (q p i : ℕ) : schubertExp q p i = (-1 : ℤ) ^ ((i * q) / p) := by
  rw [schubertExp]

lemma schubertExp_eq_one_or_neg_one (q p i : ℕ) :
    schubertExp q p i = 1 ∨ schubertExp q p i = -1 := by
  rw [schubertExp]
  rcases Nat.even_or_odd ((i * q) / p) with h | h
  exacts [Or.inl h.neg_one_pow, Or.inr h.neg_one_pow]

/-- The $i$-th letter of the Schubert word: $a^{\varepsilon_i}$ for odd $i$ and
$b^{\varepsilon_i}$ for even $i$, in $F_2$ on generators `0` ($a$) and `1` ($b$). -/
def schubertLetter (q p i : ℕ) : FreeGroup (Fin 2) :=
  (if Odd i then FreeGroup.of (0 : Fin 2) else FreeGroup.of (1 : Fin 2)) ^ schubertExp q p i

lemma schubertLetter_def (q p i : ℕ) :
    schubertLetter q p i =
      (if Odd i then FreeGroup.of (0 : Fin 2) else FreeGroup.of (1 : Fin 2)) ^
        schubertExp q p i := by rw [schubertLetter]

/-- The Schubert word $w = a^{\varepsilon_1} b^{\varepsilon_2} \cdots a^{\varepsilon_{p-2}}
b^{\varepsilon_{p-1}} \in F_2$. -/
def schubertWord (q p : ℕ) : FreeGroup (Fin 2) :=
  ((List.range' 1 (p - 1)).map (schubertLetter q p)).prod

lemma schubertWord_def (q p : ℕ) :
    schubertWord q p = ((List.range' 1 (p - 1)).map (schubertLetter q p)).prod := by
  rw [schubertWord]

/-- The reversed Schubert word $w^* = b^{\varepsilon_{p-1}} a^{\varepsilon_{p-2}} \cdots
b^{\varepsilon_2} a^{\varepsilon_1} \in F_2$. -/
def schubertWordRev (q p : ℕ) : FreeGroup (Fin 2) :=
  ((List.range' 1 (p - 1)).reverse.map (schubertLetter q p)).prod

lemma schubertWordRev_def (q p : ℕ) :
    schubertWordRev q p = ((List.range' 1 (p - 1)).reverse.map (schubertLetter q p)).prod := by
  rw [schubertWordRev]

/-- The defining relator $w a (b w)^{-1} \in F_2$ of the two-bridge knot group $G(q, p)$. -/
def schubertRel (q p : ℕ) : FreeGroup (Fin 2) :=
  schubertWord q p * FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2) * schubertWord q p)⁻¹

lemma schubertRel_def (q p : ℕ) :
    schubertRel q p =
      schubertWord q p * FreeGroup.of (0 : Fin 2) *
        (FreeGroup.of (1 : Fin 2) * schubertWord q p)⁻¹ := by rw [schubertRel]

/-- The two-bridge knot group $G(q, p) = \langle a, b \mid w a = b w \rangle$ presented as the
quotient of $F_2$ by the single Schubert relator `schubertRel q p`. -/
@[expose] def TwoBridgeGroup (q p : ℕ) : Type :=
  PresentedGroup ({schubertRel q p} : Set (FreeGroup (Fin 2)))

lemma twoBridgeGroup_def (q p : ℕ) :
    TwoBridgeGroup q p = PresentedGroup ({schubertRel q p} : Set (FreeGroup (Fin 2))) := rfl

/-- Group structure on `KnotTheory.TwoBridge.TwoBridgeGroup`. -/
instance instGroup (q p : ℕ) : Group (TwoBridgeGroup q p) :=
  inferInstanceAs (Group (PresentedGroup ({schubertRel q p} : Set (FreeGroup (Fin 2)))))

/-- Canonical quotient homomorphism $F_2 \twoheadrightarrow G(q, p)$. -/
def mk (q p : ℕ) : FreeGroup (Fin 2) →* TwoBridgeGroup q p :=
  PresentedGroup.mk ({schubertRel q p} : Set (FreeGroup (Fin 2)))

lemma mk_def (q p : ℕ) :
    mk q p = PresentedGroup.mk ({schubertRel q p} : Set (FreeGroup (Fin 2))) := by rw [mk]

lemma mk_surjective (q p : ℕ) : Function.Surjective (mk q p) := PresentedGroup.mk_surjective _

/-- First meridian generator $a = \bar{x}_0 \in G(q, p)$. -/
def genA (q p : ℕ) : TwoBridgeGroup q p :=
  PresentedGroup.of (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) (0 : Fin 2)

lemma genA_def (q p : ℕ) :
    genA q p = PresentedGroup.of (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) 0 := by
  rw [genA]

/-- Second meridian generator $b = \bar{x}_1 \in G(q, p)$. -/
def genB (q p : ℕ) : TwoBridgeGroup q p :=
  PresentedGroup.of (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) (1 : Fin 2)

lemma genB_def (q p : ℕ) :
    genB q p = PresentedGroup.of (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) 1 := by
  rw [genB]

@[simp, grind =] lemma mk_of_zero (q p : ℕ) : mk q p (FreeGroup.of (0 : Fin 2)) = genA q p := by
  rw [mk, genA, PresentedGroup.of]; rfl

@[simp, grind =] lemma mk_of_one (q p : ℕ) : mk q p (FreeGroup.of (1 : Fin 2)) = genB q p := by
  rw [mk, genB, PresentedGroup.of]; rfl

/-- Preferred meridian $\mu = a \in G(q, p)$ of the two-bridge knot group. -/
def meridian (q p : ℕ) : TwoBridgeGroup q p := genA q p

lemma meridian_def (q p : ℕ) : meridian q p = genA q p := by rw [meridian]

/-- Total writhe correction exponent $\varepsilon(q, p) = -2 \sum_{i=1}^{p-1} \varepsilon_i(q, p)$
for the canonical longitude of $G(q, p)$. -/
def schubertEpsilon (q p : ℕ) : ℤ := -2 * ∑ i ∈ Finset.Icc 1 (p - 1), schubertExp q p i

lemma schubertEpsilon_def (q p : ℕ) :
    schubertEpsilon q p = -2 * ∑ i ∈ Finset.Icc 1 (p - 1), schubertExp q p i := by
  rw [schubertEpsilon]

/-- Canonical longitude $\lambda = w^* w a^{\varepsilon} \in G(q, p)$ of the two-bridge knot
group. -/
def longitude (q p : ℕ) : TwoBridgeGroup q p :=
  mk q p (schubertWordRev q p * schubertWord q p * FreeGroup.of (0 : Fin 2) ^ schubertEpsilon q p)

lemma longitude_def (q p : ℕ) :
    longitude q p =
      mk q p (schubertWordRev q p * schubertWord q p *
        FreeGroup.of (0 : Fin 2) ^ schubertEpsilon q p) := by rw [longitude]

/-- Defining Schubert relation $\bar{w} a = b \bar{w}$ in `TwoBridgeGroup q p`. -/
theorem rel_eq (q p : ℕ) :
    mk q p (schubertWord q p) * genA q p = genB q p * mk q p (schubertWord q p) := by
  have h : mk q p (schubertRel q p) = 1 :=
    PresentedGroup.one_of_mem (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) rfl
  rw [schubertRel, map_mul, map_mul, map_inv, map_mul, mk_of_zero, mk_of_one] at h
  exact mul_inv_eq_one.mp h

/-- In `TwoBridgeGroup q p`, the second generator $b$ is conjugate to $a$ via the Schubert word:
$b = \bar{w} a \bar{w}^{-1}$. -/
theorem genA_conjugate_genB (q p : ℕ) :
    genB q p = mk q p (schubertWord q p) * genA q p * (mk q p (schubertWord q p))⁻¹ := by
  rw [rel_eq, mul_inv_cancel_right]

private lemma lift_rels {G : Type*} [Group G] {q p : ℕ} {gA gB : G}
    (hrel : FreeGroup.lift ![gA, gB] (schubertWord q p) * gA =
      gB * FreeGroup.lift ![gA, gB] (schubertWord q p))
    (r : FreeGroup (Fin 2)) (hr : r ∈ ({schubertRel q p} : Set (FreeGroup (Fin 2)))) :
    FreeGroup.lift ![gA, gB] r = 1 := by
  rcases Set.mem_singleton_iff.mp hr with rfl
  rw [schubertRel, map_mul, map_mul, map_inv, map_mul]
  simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_inv_eq_one.mpr hrel

/-- Universal homomorphism out of `TwoBridgeGroup q p` determined by images `(gA, gB)` satisfying
the Schubert relation $W g_A = g_B W$. -/
def lift {G : Type*} [Group G] {q p : ℕ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (schubertWord q p) * gA =
      gB * FreeGroup.lift ![gA, gB] (schubertWord q p)) : TwoBridgeGroup q p →* G :=
  PresentedGroup.toGroup (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) (lift_rels hrel)

@[simp, grind =] lemma lift_genA {G : Type*} [Group G] {q p : ℕ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (schubertWord q p) * gA =
      gB * FreeGroup.lift ![gA, gB] (schubertWord q p)) :
    lift gA gB hrel (genA q p) = gA :=
  PresentedGroup.toGroup.of (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2))))
    (lift_rels hrel) (x := (0 : Fin 2))

@[simp, grind =] lemma lift_genB {G : Type*} [Group G] {q p : ℕ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (schubertWord q p) * gA =
      gB * FreeGroup.lift ![gA, gB] (schubertWord q p)) :
    lift gA gB hrel (genB q p) = gB :=
  PresentedGroup.toGroup.of (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2))))
    (lift_rels hrel) (x := (1 : Fin 2))

@[ext] lemma hom_ext {G : Type*} [Group G] {q p : ℕ} {f g : TwoBridgeGroup q p →* G}
    (hA : f (genA q p) = g (genA q p)) (hB : f (genB q p) = g (genB q p)) : f = g :=
  PresentedGroup.ext (rels := ({schubertRel q p} : Set (FreeGroup (Fin 2)))) fun i ↦ by
    fin_cases i <;> assumption

/-- Any homomorphism out of `TwoBridgeGroup q p` pulls back along `mk q p` to the free-group lift
of its values on `genA` and `genB`. -/
lemma map_mk {G : Type*} [Group G] {q p : ℕ} (ρ : TwoBridgeGroup q p →* G)
    (w : FreeGroup (Fin 2)) :
    ρ (mk q p w) = FreeGroup.lift ![ρ (genA q p), ρ (genB q p)] w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (ρ.comp (mk q p)) _ fun i ↦ by
      fin_cases i <;> simp [FreeGroup.lift_apply_of]) w

@[simp, grind =] lemma lift_mk {G : Type*} [Group G] {q p : ℕ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (schubertWord q p) * gA =
      gB * FreeGroup.lift ![gA, gB] (schubertWord q p)) (w : FreeGroup (Fin 2)) :
    lift gA gB hrel (mk q p w) = FreeGroup.lift ![gA, gB] w := by rw [map_mk, lift_genA, lift_genB]

/-- For the trefoil $(q, p) = (1, 3)$, the Schubert word is $w = a b$. -/
theorem schubertWord_one_three :
    schubertWord 1 3 = FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) := by
  simp [schubertWord, schubertLetter, schubertExp, List.range']

/-- For the trefoil $(q, p) = (1, 3)$, the reversed Schubert word is $w^* = b a$. -/
theorem schubertWordRev_one_three :
    schubertWordRev 1 3 = FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) := by
  simp [schubertWordRev, schubertLetter, schubertExp, List.range']

/-- In the trefoil group $G(1, 3)$, the generators satisfy the braid relation $a b a = b a b$. -/
theorem trefoil_braid_rel :
    genA 1 3 * genB 1 3 * genA 1 3 = genB 1 3 * genA 1 3 * genB 1 3 := by
  have h := rel_eq 1 3
  rw [schubertWord_one_three, map_mul, mk_of_zero, mk_of_one, ← mul_assoc] at h; exact h

/-- Every two-bridge group `TwoBridgeGroup q p` is nontrivial (via its abelianization surjection
onto $\mathbb{Z}$ sending $a, b \mapsto 1$). -/
instance instNontrivial (q p : ℕ) : Nontrivial (TwoBridgeGroup q p) := by
  let φ : TwoBridgeGroup q p →* Multiplicative ℤ :=
    lift (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 1) (mul_comm _ _)
  exact ⟨⟨genA q p, 1, fun h ↦ by
    simpa [φ] using congr_arg (Multiplicative.toAdd ∘ φ) h⟩⟩

/-! ### Palindromic Symmetry and Riley's Matrix Relation -/

/-- Palindromic symmetry of Schubert exponents: for odd $q$ coprime to $p$ and
$1 \le i \le p - 1$, we have $\varepsilon_{p - i}(q, p) = \varepsilon_i(q, p)$. -/
theorem schubertExp_symm {q p i : ℕ} (hq : Odd q) (hcop : Nat.Coprime q p)
    (hi1 : 1 ≤ i) (hi2 : i ≤ p - 1) :
    schubertExp q p (p - i) = schubertExp q p i := by
  have hip : i < p := by omega
  have hq_pos : 0 < q := by rcases hq with ⟨k, rfl⟩; omega
  have hr_pos : 0 < (i * q) % p := Nat.pos_of_ne_zero fun h0 ↦
    Nat.not_lt.mpr (Nat.le_of_dvd (by omega)
      (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))) hip
  have hr_lt : (i * q) % p < p := Nat.mod_lt _ (by omega)
  have hdiv_lt : (i * q) / p < q :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (mul_comm p q ▸ Nat.mul_lt_mul_of_pos_right hip hq_pos)
  have hmod_eq : i * q = p * ((i * q) / p) + (i * q) % p := (Nat.div_add_mod (i * q) p).symm
  have hdecomp : (p - i) * q = (p - (i * q) % p) + p * (q - 1 - (i * q) / p) := by
    have hsum : (p - i) * q + i * q = p * q := by rw [← Nat.add_mul, Nat.sub_add_cancel hip.le]
    have hmul : p * (q - 1 - (i * q) / p) + p * ((i * q) / p) + p = p * q := by
      rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    omega
  rw [schubertExp, schubertExp, hdecomp, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]
  rcases hq with ⟨k, rfl⟩
  rcases Nat.even_or_odd ((i * (2 * k + 1)) / p) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show 2 * k + 1 - 1 - (i * (2 * k + 1)) / p = 2 * (k - r) by omega,
      (even_two_mul _).neg_one_pow, show (i * (2 * k + 1)) / p = 2 * r by omega,
      (even_two_mul _).neg_one_pow]
  · rw [show 2 * k + 1 - 1 - (i * (2 * k + 1)) / p = 2 * (k - r - 1) + 1 by omega,
      (odd_two_mul_add_one _).neg_one_pow, hr, (odd_two_mul_add_one _).neg_one_pow]

section CommRing

variable {F : Type*} [CommRing F]

/-- Riley polynomial evaluation $\phi_{q,p}(m, u) = W_{0,0} + (m^{-1} - m) W_{0,1}$, where
$W = \mathrm{lift}(G(m), H(m, u))(w) \in \mathrm{SL}_2(F)$. -/
def rileyPolyEval (q p : ℕ) (m : Fˣ) (u : F) : F :=
  let W : Matrix (Fin 2) (Fin 2) F :=
    (FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) : SL(2, F))
  W 0 0 + ((↑m⁻¹ : F) - (m : F)) * W 0 1

lemma rileyPolyEval_def (q p : ℕ) (m : Fˣ) (u : F) :
    rileyPolyEval q p m u =
      ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) : SL(2, F)) :
          Matrix (Fin 2) (Fin 2) F) 0 0 +
        ((↑m⁻¹ : F) - (m : F)) *
          ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) : SL(2, F)) :
              Matrix (Fin 2) (Fin 2) F) 0 1 := by rw [rileyPolyEval]

/-- The Riley involution matrix $J(u) = \begin{psmallmatrix} 0 & 1 \\ -u & 0 \end{psmallmatrix}$
over any commutative ring $F$. -/
def J (u : F) : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![0, 1], ![-u, 0]]

lemma J_def (u : F) : J u = Matrix.of ![![0, 1], ![-u, 0]] := by rw [J]

@[simp, grind =] lemma J_apply_00 (u : F) : J u 0 0 = 0 := by rw [J]; rfl

@[simp, grind =] lemma J_apply_01 (u : F) : J u 0 1 = 1 := by rw [J]; rfl

@[simp, grind =] lemma J_apply_10 (u : F) : J u 1 0 = -u := by rw [J]; rfl

@[simp, grind =] lemma J_apply_11 (u : F) : J u 1 1 = 0 := by rw [J]; rfl

/-- Over any commutative ring $F$, $J(u) G(m)^{-1} = H(m, u) J(u)$. -/
theorem J_mul_rileyG_inv (m : Fˣ) (u : F) :
    J u * (((Riley.rileyG m)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      (Riley.rileyH m u : Matrix (Fin 2) (Fin 2) F) * J u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of, mul_comm]

/-- Over any commutative ring $F$, $J(u) H(m, u)^{-1} = G(m) J(u)$. -/
theorem J_mul_rileyH_inv (m : Fˣ) (u : F) :
    J u * (((Riley.rileyH m u)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      (Riley.rileyG m : Matrix (Fin 2) (Fin 2) F) * J u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of, mul_comm]

/-- Over any commutative ring $F$, $J(u) G(m) = H(m, u)^{-1} J(u)$. -/
theorem J_mul_rileyG (m : Fˣ) (u : F) :
    J u * (Riley.rileyG m : Matrix (Fin 2) (Fin 2) F) =
      (((Riley.rileyH m u)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * J u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of, mul_comm]

/-- Over any commutative ring $F$, $J(u) H(m, u) = G(m)^{-1} J(u)$. -/
theorem J_mul_rileyH (m : Fˣ) (u : F) :
    J u * (Riley.rileyH m u : Matrix (Fin 2) (Fin 2) F) =
      (((Riley.rileyG m)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * J u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of, mul_comm]

private lemma J_mul_list_prod {α : Type*} (u : F) (l : List α) (f g : α → SL(2, F))
    (h : ∀ a ∈ l, J u * (f a : Matrix (Fin 2) (Fin 2) F) =
      (g a : Matrix (Fin 2) (Fin 2) F) * J u) :
    J u * (((l.map f).prod : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      (((l.map g).prod : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * J u := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul]
    rw [← Matrix.mul_assoc, h a List.mem_cons_self, Matrix.mul_assoc,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx)), Matrix.mul_assoc]

private lemma range'_one_reverse_eq_map (p : ℕ) :
    (List.range' 1 (p - 1)).reverse = (List.range' 1 (p - 1)).map (fun i ↦ p - i) := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.getElem_reverse, List.length_range', List.getElem_range', List.getElem_map]
  simp only [List.length_reverse, List.length_range'] at hk₁; omega

/-- Palindromic Riley symmetry: for odd coprime $q, p$ and any commutative ring $F$,
$J(u) W^{-1} = W J(u)$ where $W = \mathrm{lift}(G(m), H(m, u))(w) \in \mathrm{SL}_2(F)$. -/
theorem J_mul_schubertWord_inv {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p)
    (m : Fˣ) (u : F) :
    J u * (((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u]
        (schubertWord q p))⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F) * J u := by
  let φ : FreeGroup (Fin 2) →* SL(2, F) := FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u]
  have hW : φ (schubertWord q p) =
      ((List.range' 1 (p - 1)).map (fun i ↦ φ (schubertLetter q p i))).prod := by
    rw [schubertWord, map_list_prod, List.map_map]; rfl
  have hWinv : (φ (schubertWord q p))⁻¹ =
      ((List.range' 1 (p - 1)).map (fun i ↦ (φ (schubertLetter q p (p - i)))⁻¹)).prod := by
    rw [hW, List.prod_inv_reverse, ← List.map_reverse, ← List.map_reverse,
      range'_one_reverse_eq_map, List.map_map, List.map_map]; rfl
  change J u * (((φ (schubertWord q p))⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
    ((φ (schubertWord q p) : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * J u
  rw [hWinv, hW]
  refine J_mul_list_prod u (List.range' 1 (p - 1))
    (fun i ↦ (φ (schubertLetter q p (p - i)))⁻¹) (fun i ↦ φ (schubertLetter q p i)) ?_
  intro i hi; rcases List.mem_range'.mp hi with ⟨j, hj, rfl⟩
  have hsymm := schubertExp_symm hq hcop (i := 1 + 1 * j) (by omega) (by omega)
  have hodd_iff : Odd (p - (1 + 1 * j)) ↔ ¬ Odd (1 + 1 * j) := by
    rcases hp with ⟨k, rfl⟩
    refine ⟨fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ by omega, fun hne ↦ ?_⟩
    rcases Nat.not_odd_iff_even.mp hne with ⟨s, hs⟩; exact ⟨k - s, by omega⟩
  rw [schubertLetter, schubertLetter, hsymm, map_zpow, map_zpow]
  rcases schubertExp_eq_one_or_neg_one q p (1 + 1 * j) with hε | hε <;>
    by_cases ho : Odd (1 + 1 * j) <;>
    simp only [hε, zpow_one, zpow_neg_one, inv_inv, ho, hodd_iff, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, φ, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  exacts [J_mul_rileyH_inv m u, J_mul_rileyG_inv m u, J_mul_rileyH m u, J_mul_rileyG m u]

/-- Entry symmetry of the Schubert word matrix: for odd coprime $q, p$ and any commutative ring
$F$, $W_{1,0} = u \, W_{0,1}$. -/
theorem schubertWord_entry_10 {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p)
    (m : Fˣ) (u : F) :
    ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F) 1 0 =
      u * ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F) 0 1 := by
  have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1)
    (J_mul_schubertWord_inv hq hp hcop m u)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    J_apply_10, J_apply_11, J_apply_01] at h
  linear_combination -h

/-- Riley representation criterion: for odd coprime $q, p$ and any commutative ring $F$, the
Schubert relation $W G(m) = H(m, u) W$ holds in $\mathrm{SL}_2(F)$ if and only if
$\phi_{q,p}(m, u) = 0$. -/
theorem riley_rel_iff {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p)
    (m : Fˣ) (u : F) :
    FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) * Riley.rileyG m =
      Riley.rileyH m u * FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) ↔
      rileyPolyEval q p m u = 0 := by
  have hw10 := schubertWord_entry_10 hq hp hcop m u
  constructor
  · intro h
    have h01 := congr_arg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) h
    simp only [Matrix.SpecialLinearGroup.coe_mul, Riley.coe_rileyG, Riley.coe_rileyH,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    rw [rileyPolyEval]; linear_combination h01
  · intro hφ
    rw [rileyPolyEval] at hφ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul, Riley.coe_rileyG,
        Riley.coe_rileyH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · linear_combination hφ
    · linear_combination -u * hφ + ((m : F) - (↑m⁻¹ : F)) * hw10
    · linear_combination hw10

/-- Trace formula for the Riley polynomial: for odd coprime $q, p$ and any commutative ring $F$,
$\mathrm{tr}(J(u) W G(m)) = -u \, \phi_{q,p}(m, u)$. -/
theorem trace_J_mul_schubertWord_mul_rileyG {q p : ℕ} (hq : Odd q) (hp : Odd p)
    (hcop : Nat.Coprime q p) (m : Fˣ) (u : F) :
    (J u * ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) *
        Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)).trace =
      -u * rileyPolyEval q p m u := by
  have hw10 := schubertWord_entry_10 hq hp hcop m u
  rw [rileyPolyEval]
  simp only [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Riley.coe_rileyG,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    J_apply_00, J_apply_01, J_apply_10, J_apply_11]
  linear_combination (m : F) * hw10

/-- For the trefoil $(q, p) = (1, 3)$, the Riley polynomial evaluation simplifies to
$\phi_{1,3}(m, u) = u + m^2 - 1 + m^{-2}$. -/
theorem rileyPolyEval_one_three (m : Fˣ) (u : F) :
    rileyPolyEval 1 3 m u = u + (m : F) ^ 2 - 1 + (↑m⁻¹ : F) ^ 2 := by
  rw [rileyPolyEval, schubertWord_one_three, map_mul]
  simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.SpecialLinearGroup.coe_mul, Riley.coe_rileyG, Riley.coe_rileyH, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply]
  linear_combination -Units.mul_inv m

/-- Canonical Riley $\mathrm{SL}_2(F)$-representation of `TwoBridgeGroup q p` associated to a
solution $(m, u)$ of $\phi_{q,p}(m, u) = 0$ (for odd coprime $q, p$). -/
def rileyRep {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p) (m : Fˣ) (u : F)
    (hφ : rileyPolyEval q p m u = 0) : TwoBridgeGroup q p →* SL(2, F) :=
  lift (Riley.rileyG m) (Riley.rileyH m u) ((riley_rel_iff hq hp hcop m u).mpr hφ)

@[simp, grind =] lemma rileyRep_genA {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p)
    (m : Fˣ) (u : F) (hφ : rileyPolyEval q p m u = 0) :
    rileyRep hq hp hcop m u hφ (genA q p) = Riley.rileyG m := lift_genA _ _ _

@[simp, grind =] lemma rileyRep_genB {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p)
    (m : Fˣ) (u : F) (hφ : rileyPolyEval q p m u = 0) :
    rileyRep hq hp hcop m u hφ (genB q p) = Riley.rileyH m u := lift_genB _ _ _

/-! ### $\mathrm{SL}_2$ Character Coordinates and Two-Bridge Character Varieties -/

/-- The $\mathrm{SL}_2$-character $\chi_\rho(\gamma) = \mathrm{tr}(\rho(\gamma))$ of a
representation $\rho : \Gamma \to \mathrm{SL}_2(F)$. -/
def sl2Char {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) (γ : Γ) : F :=
  (ρ γ : Matrix (Fin 2) (Fin 2) F).trace

lemma sl2Char_def {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) (γ : Γ) :
    sl2Char ρ γ = (ρ γ : Matrix (Fin 2) (Fin 2) F).trace := by rw [sl2Char]

@[simp, grind =] lemma sl2Char_one {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) :
    sl2Char ρ 1 = 2 := by
  rw [sl2Char, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

private lemma trace_conj_sl2 (P M : SL(2, F)) :
    ((P * M * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace =
      (M : Matrix (Fin 2) (Fin 2) F).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- For any $\mathrm{SL}_2$-representation, $\chi_\rho(\gamma^{-1}) = \chi_\rho(\gamma)$. -/
lemma sl2Char_inv {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) (γ : Γ) :
    sl2Char ρ γ⁻¹ = sl2Char ρ γ := by
  rw [sl2Char, sl2Char, map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_fin_two,
    Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

/-- Character invariance under conjugation in the domain group:
$\chi_\rho(g \gamma g^{-1}) = \chi_\rho(\gamma)$. -/
lemma sl2Char_conj_elem {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) (g γ : Γ) :
    sl2Char ρ (g * γ * g⁻¹) = sl2Char ρ γ := by
  rw [sl2Char, sl2Char, map_mul, map_mul, map_inv]; exact trace_conj_sl2 (ρ g) (ρ γ)

/-- Character invariance under $\mathrm{SL}_2(F)$-conjugation of the representation. -/
lemma sl2Char_conj {Γ : Type*} [Group Γ] (P : SL(2, F)) (ρ : Γ →* SL(2, F)) (γ : Γ) :
    sl2Char ((MulAut.conj P).toMonoidHom.comp ρ) γ = sl2Char ρ γ := trace_conj_sl2 P (ρ γ)

/-- Fricke trace identity: $\chi_\rho(g h) + \chi_\rho(g h^{-1}) = \chi_\rho(g) \chi_\rho(h)$ for
every $\mathrm{SL}_2(F)$-representation. -/
theorem sl2Char_mul_add_mul_inv {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) (g h : Γ) :
    sl2Char ρ (g * h) + sl2Char ρ (g * h⁻¹) = sl2Char ρ g * sl2Char ρ h := by
  rw [sl2Char, sl2Char, sl2Char, sl2Char, map_mul, map_mul, map_inv,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Two-bridge character coordinates $(x, y) = (\chi_\rho(a), \chi_\rho(a b^{-1})) \in F \times F$
of a representation $\rho : G(q, p) \to \mathrm{SL}_2(F)$. -/
def twoBridgeCharCoords {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F)) : F × F :=
  (sl2Char ρ (genA q p), sl2Char ρ (genA q p * (genB q p)⁻¹))

lemma twoBridgeCharCoords_def {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F)) :
    twoBridgeCharCoords ρ = (sl2Char ρ (genA q p), sl2Char ρ (genA q p * (genB q p)⁻¹)) := by
  rw [twoBridgeCharCoords]

@[simp, grind =] lemma twoBridgeCharCoords_fst {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F)) :
    (twoBridgeCharCoords ρ).1 = sl2Char ρ (genA q p) := by rw [twoBridgeCharCoords]

@[simp, grind =] lemma twoBridgeCharCoords_snd {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F)) :
    (twoBridgeCharCoords ρ).2 = sl2Char ρ (genA q p * (genB q p)⁻¹) := by
  rw [twoBridgeCharCoords]

/-- Since $a$ and $b$ are conjugate in `TwoBridgeGroup q p`, $\chi_\rho(b) = \chi_\rho(a)$. -/
lemma sl2Char_genB_eq_genA {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F)) :
    sl2Char ρ (genB q p) = sl2Char ρ (genA q p) := by rw [genA_conjugate_genB, sl2Char_conj_elem]

/-- Conjugate representations of `TwoBridgeGroup q p` have identical character coordinates. -/
theorem twoBridgeCharCoords_conj {q p : ℕ} (P : SL(2, F))
    (ρ : TwoBridgeGroup q p →* SL(2, F)) :
    twoBridgeCharCoords ((MulAut.conj P).toMonoidHom.comp ρ) = twoBridgeCharCoords ρ :=
  Prod.ext (sl2Char_conj P ρ _) (sl2Char_conj P ρ _)

/-- Character values of a Riley representation sending $a \mapsto G(m)$ and $b \mapsto H(m, u)$:
$\chi_\rho(a) = \chi_\rho(b) = m + m^{-1}$, $\chi_\rho(a b^{-1}) = 2 - u$, and
$\chi_\rho(a b) = (m + m^{-1})^2 - (2 - u)$. -/
theorem twoBridgeCharCoords_riley {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F))
    (m : Fˣ) (u : F) (hA : ρ (genA q p) = Riley.rileyG m)
    (hB : ρ (genB q p) = Riley.rileyH m u) :
    sl2Char ρ (genA q p) = (m : F) + (↑m⁻¹ : F) ∧
      sl2Char ρ (genB q p) = (m : F) + (↑m⁻¹ : F) ∧
      sl2Char ρ (genA q p * (genB q p)⁻¹) = 2 - u ∧
      sl2Char ρ (genA q p * genB q p) = ((m : F) + (↑m⁻¹ : F)) ^ 2 - (2 - u) := by
  have htrA : sl2Char ρ (genA q p) = (m : F) + (↑m⁻¹ : F) := by
    rw [sl2Char, hA, Riley.coe_rileyG, Matrix.trace_fin_two]; simp
  have htrABinv : sl2Char ρ (genA q p * (genB q p)⁻¹) = 2 - u := by
    rw [sl2Char, map_mul, map_inv, hA, hB, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Riley.coe_rileyG, Riley.coe_rileyH,
      Matrix.adjugate_fin_two_of, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination 2 * Units.mul_inv m
  refine ⟨htrA, by rw [sl2Char_genB_eq_genA, htrA], htrABinv, ?_⟩
  have hfr := sl2Char_mul_add_mul_inv ρ (genA q p) (genB q p)
  rw [sl2Char_genB_eq_genA, htrA, htrABinv] at hfr; linear_combination hfr

end CommRing

section Field

variable {F : Type*} [Field F]

/-- Over a field $F$, a representation $\rho : G(q, p) \to \mathrm{SL}_2(F)$ is reducible if and
only if its generating pair $(\rho(a), \rho(b))$ is reducible. -/
theorem isReducibleSL2Rep_twoBridgeGroup_iff {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F)) :
    Riley.IsReducibleSL2Rep ρ ↔ Riley.IsReducibleSL2Family ![ρ (genA q p), ρ (genB q p)] := by
  constructor
  · intro h
    rcases Riley.isReducibleSL2Rep_iff.mp h with ⟨v, hv, heig⟩
    rw [Riley.isReducibleSL2Family_iff]
    exact ⟨v, hv, fun i ↦ by
      fin_cases i <;> [simpa using heig (genA q p); simpa using heig (genB q p)]⟩
  · intro hfam
    rcases Riley.isReducibleSL2Rep_iff.mp
        ((Riley.isReducibleSL2Rep_freeGroup_lift_iff ![ρ (genA q p), ρ (genB q p)]).mpr hfam) with
      ⟨v, hv, heig⟩
    rw [Riley.isReducibleSL2Rep_iff]
    exact ⟨v, hv, fun γ ↦ by
      rcases mk_surjective q p γ with ⟨w, rfl⟩; rw [map_mk]; exact heig w⟩

private lemma eigval_ne_zero_sl2 (M : SL(2, F)) (v : Fin 2 → F) (hv : v ≠ 0) (c : F)
    (hc : (M : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v) : c ≠ 0 := by
  intro h0
  have hinv : (((M⁻¹ * M : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)).mulVec v = v := by
    rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hc, h0, zero_smul,
    Matrix.mulVec_zero] at hinv; exact hv hinv.symm

private lemma trace_eq_two_of_mulVec_eq_self (M : SL(2, F)) (v : Fin 2 → F) (hv : v ≠ 0)
    (heig : (M : Matrix (Fin 2) (Fin 2) F).mulVec v = v) :
    (M : Matrix (Fin 2) (Fin 2) F).trace = 2 := by
  have h0 := congr_fun heig 0; have h1 := congr_fun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hdet : (M : Matrix (Fin 2) (Fin 2) F) 0 0 * (M : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) F) 0 1 * (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    have hd := M.2; rwa [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1' ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    apply mul_right_cancel₀ hv1
    linear_combination (M : Matrix (Fin 2) (Fin 2) F) 1 0 * h0 -
      ((M : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) * h1 + v 1 * hdet
  · apply mul_right_cancel₀ hv0
    linear_combination -((M : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) * h0 +
      (M : Matrix (Fin 2) (Fin 2) F) 0 1 * h1 + v 0 * hdet

/-- Every reducible representation $\rho : G(q, p) \to \mathrm{SL}_2(F)$ satisfies
$\chi_\rho(a b^{-1}) = 2$. -/
theorem twoBridgeCharCoords_of_isReducible {q p : ℕ} (ρ : TwoBridgeGroup q p →* SL(2, F))
    (hred : Riley.IsReducibleSL2Rep ρ) :
    sl2Char ρ (genA q p * (genB q p)⁻¹) = 2 := by
  rcases Riley.isReducibleSL2Rep_iff.mp hred with ⟨v, hv, heig⟩
  rcases heig (genA q p) with ⟨cA, hcA⟩; rcases heig (genB q p) with ⟨cB, hcB⟩
  rcases heig (mk q p (schubertWord q p)) with ⟨cW, hcW⟩
  have hW_ne : cW ≠ 0 := eigval_ne_zero_sl2 _ v hv cW hcW
  have hB_ne : cB ≠ 0 := eigval_ne_zero_sl2 _ v hv cB hcB
  have hrel := congr_arg (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) F).mulVec v) (rel_eq q p)
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hcA, hcW,
    Matrix.mulVec_smul, hcB, smul_smul] at hrel
  have hcAB : cA = cB := mul_right_cancel₀ hW_ne <| by
    have h0 : (cA * cW - cW * cB) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact hrel
    linear_combination sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv)
  have hBinv :
      ((ρ (genB q p)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).mulVec v = cB⁻¹ • v := by
    have h1 : (((ρ (genB q p))⁻¹ * ρ (genB q p) : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F).mulVec v = v := by
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hcB, Matrix.mulVec_smul] at h1
    rw [map_inv]; simpa [inv_smul_smul₀ hB_ne] using congr_arg (fun w ↦ cB⁻¹ • w) h1
  refine trace_eq_two_of_mulVec_eq_self _ v hv ?_
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hBinv,
    Matrix.mulVec_smul, hcA, smul_smul, hcAB, inv_mul_cancel₀ hB_ne, one_smul]

/-- The trivial representation of `TwoBridgeGroup q p` into $\mathrm{SL}_2(F)$ is reducible
(non-vacuity witness for `IsReducibleSL2Rep`). -/
theorem isReducibleSL2Rep_trivialRep (q p : ℕ) :
    Riley.IsReducibleSL2Rep (1 : TwoBridgeGroup q p →* SL(2, F)) := by
  rw [Riley.isReducibleSL2Rep_iff]
  exact ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), fun _ ↦ ⟨1, by simp⟩⟩

/-- The classical parabolic $\mathrm{SL}_2(F)$-representation of the trefoil group $G(1, 3)$
sending $a \mapsto G(1)$ and $b \mapsto H(1, -1)$, defined over every field $F$. -/
def trefoilParabolicRep : TwoBridgeGroup 1 3 →* SL(2, F) :=
  rileyRep odd_one (by decide) (by decide) (1 : Fˣ) (-1) (by rw [rileyPolyEval_one_three]; simp)

lemma trefoilParabolicRep_def : trefoilParabolicRep (F := F) =
    rileyRep odd_one (by decide) (by decide) (1 : Fˣ) (-1)
      (by rw [rileyPolyEval_one_three]; simp) := by rfl

@[simp, grind =] lemma trefoilParabolicRep_genA :
    trefoilParabolicRep (F := F) (genA 1 3) = Riley.rileyG (1 : Fˣ) := by
  rw [trefoilParabolicRep_def, rileyRep_genA]

@[simp, grind =] lemma trefoilParabolicRep_genB :
    trefoilParabolicRep (F := F) (genB 1 3) = Riley.rileyH (1 : Fˣ) (-1) := by
  rw [trefoilParabolicRep_def, rileyRep_genB]

/-- Over every field $F$, `trefoilParabolicRep` is an irreducible $\mathrm{SL}_2(F)$-representation
of the trefoil group $G(1, 3)$ (positive witness for irreducibility). -/
theorem not_isReducibleSL2Rep_trefoilParabolicRep :
    ¬ Riley.IsReducibleSL2Rep (trefoilParabolicRep (F := F)) := by
  rw [isReducibleSL2Rep_twoBridgeGroup_iff, trefoilParabolicRep_genA, trefoilParabolicRep_genB,
    Riley.isReducibleSL2Family_rileyPair_iff]
  simp [neg_eq_zero, one_ne_zero]

/-- Character coordinates of `trefoilParabolicRep` are $(2, 3)$. -/
theorem twoBridgeCharCoords_trefoilParabolicRep :
    twoBridgeCharCoords (trefoilParabolicRep (F := F)) = (2, 3) := by
  have h := twoBridgeCharCoords_riley (trefoilParabolicRep (F := F)) (1 : Fˣ) (-1)
    trefoilParabolicRep_genA trefoilParabolicRep_genB
  exact Prod.ext (by rw [twoBridgeCharCoords_fst, h.1]; simp; norm_num)
    (by rw [twoBridgeCharCoords_snd, h.2.2.1]; norm_num)

private lemma exists_eigenvector_sl2 (M : SL(2, F)) (μ : F)
    (hchar : μ ^ 2 - (M : Matrix (Fin 2) (Fin 2) F).trace * μ + 1 = 0) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ (M : Matrix (Fin 2) (Fin 2) F).mulVec v = μ • v := by
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have hd := M.2; rwa [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at hchar
  by_cases h1 : (![A 0 1, μ - A 0 0] : Fin 2 → F) ≠ 0
  · refine ⟨![A 0 1, μ - A 0 0], h1, funext fun i ↦ ?_⟩
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    · ring
    · linear_combination -hchar - hdet
  · by_cases h2 : (![μ - A 1 1, A 1 0] : Fin 2 → F) ≠ 0
    · refine ⟨![μ - A 1 1, A 1 0], h2, funext fun i ↦ ?_⟩
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      · linear_combination -hchar - hdet
      · ring
    · push Not at h1 h2
      have h00 : A 0 0 = μ := (sub_eq_zero.mp (congr_fun h1 1)).symm
      have h10 : A 1 0 = 0 := congr_fun h2 1
      refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]

private lemma isReducibleSL2Family_conj_of (P : SL(2, F)) {ι : Type*} {M : ι → SL(2, F)}
    (h : Riley.IsReducibleSL2Family M) :
    Riley.IsReducibleSL2Family (fun i ↦ P * M i * P⁻¹) := by
  rcases Riley.isReducibleSL2Family_iff.mp h with ⟨v, hv, heig⟩
  rw [Riley.isReducibleSL2Family_iff]
  refine ⟨(P : Matrix (Fin 2) (Fin 2) F).mulVec v, fun h0 ↦ hv ?_, fun i ↦ ?_⟩
  · have h1 := congr_arg (fun w ↦ ((P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).mulVec w) h0
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1
  · rcases heig i with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]

private lemma isReducibleSL2Family_conj (P : SL(2, F)) {ι : Type*} (M : ι → SL(2, F)) :
    Riley.IsReducibleSL2Family (fun i ↦ P * M i * P⁻¹) ↔ Riley.IsReducibleSL2Family M :=
  ⟨fun h ↦ by simpa [mul_assoc] using isReducibleSL2Family_conj_of P⁻¹ h,
    isReducibleSL2Family_conj_of P⟩

private lemma det_ne_zero_of_not_isReducible_eigenvectors {A B : SL(2, F)}
    (hirr : ¬ Riley.IsReducibleSL2Family ![A, B]) {v₁ v₂ : Fin 2 → F}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {c₁ c₂ : F}
    (hA : (A : Matrix (Fin 2) (Fin 2) F).mulVec v₁ = c₁ • v₁)
    (hB : (B : Matrix (Fin 2) (Fin 2) F).mulVec v₂ = c₂ • v₂) :
    v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  intro hdet0; apply hirr
  have hv₂_span : ∃ c : F, c ≠ 0 ∧ v₂ = c • v₁ := by
    by_cases h10 : v₁ 0 = 0
    · have h11 : v₁ 1 ≠ 0 := fun h ↦ hv₁ (funext fun i ↦ by fin_cases i <;> assumption)
      have h20 : v₂ 0 = 0 := by
        rw [h10, zero_mul, zero_sub, neg_eq_zero] at hdet0
        exact (mul_eq_zero.mp hdet0).resolve_left h11
      have h21 : v₂ 1 ≠ 0 := fun h ↦ hv₂ (funext fun i ↦ by fin_cases i <;> assumption)
      exact ⟨v₂ 1 / v₁ 1, div_ne_zero h21 h11, funext fun i ↦ by
        fin_cases i <;> simp [h10, h20, div_mul_cancel₀ _ h11]⟩
    · have h20 : v₂ 0 ≠ 0 := fun h20' ↦ hv₂ <| funext fun i ↦ by
        rw [h20', mul_zero, sub_zero] at hdet0
        have h21 : v₂ 1 = 0 := (mul_eq_zero.mp hdet0).resolve_left h10
        fin_cases i <;> assumption
      refine ⟨v₂ 0 / v₁ 0, div_ne_zero h20 h10, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ h10]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
        exact ((div_eq_iff h10).mpr (by linear_combination -hdet0)).symm
  rcases hv₂_span with ⟨c, hc, hv₂_eq⟩
  rw [Riley.isReducibleSL2Family_iff]; refine ⟨v₁, hv₁, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨c₁, by simpa using hA⟩
  · refine ⟨c₂, ?_⟩
    rw [hv₂_eq, Matrix.mulVec_smul, smul_comm] at hB
    simpa [inv_smul_smul₀ hc] using congr_arg (fun w ↦ c⁻¹ • w) hB

end Field

section IsAlgClosed

variable {F : Type*} [Field F] [IsAlgClosed F]

private lemma exists_root_quadratic (b c : F) : ∃ r : F, r ^ 2 + b * r + c = 0 := by
  let f : Polynomial F := Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c)
  have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial F).degree <
      (Polynomial.X ^ 2 : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_
      (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    calc (Polynomial.C b * Polynomial.X).degree
        ≤ (Polynomial.C b).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ < 2 := by norm_num
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]; norm_num
  rcases IsAlgClosed.exists_root f hdeg with ⟨r, hr⟩
  rw [Polynomial.IsRoot.def] at hr
  simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hr
  exact ⟨r, by linear_combination hr⟩

private lemma exists_unit_add_inv_eq (x : F) : ∃ m : Fˣ, (m : F) + (↑m⁻¹ : F) = x := by
  rcases exists_root_quadratic (-x) 1 with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
  refine ⟨Units.mk0 r hr0, mul_right_cancel₀ hr0 ?_⟩
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val, add_mul, inv_mul_cancel₀ hr0]
  linear_combination hr

private lemma exists_sl2_conj_of_inv_matrix (P₀ P₀inv : Matrix (Fin 2) (Fin 2) F)
    (hP₀ : P₀ * P₀inv = 1) :
    ∃ P : SL(2, F), ∀ M : SL(2, F),
      ((P * M * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        P₀ * (M : Matrix (Fin 2) (Fin 2) F) * P₀inv := by
  have hP₀_det : P₀.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : (P₀ * P₀inv).det = 1 := by rw [hP₀, Matrix.det_one]
    rwa [Matrix.det_mul, h0, zero_mul] at h1
  rcases exists_root_quadratic 0 (-P₀.det) with ⟨s, hs0'⟩
  have hs : s ^ 2 = P₀.det := by linear_combination hs0'
  have hs0 : s ≠ 0 := fun h0 ↦ hP₀_det (by rw [← hs, h0, zero_pow two_ne_zero])
  let P : SL(2, F) := ⟨s⁻¹ • P₀, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs, inv_mul_cancel₀ hP₀_det]⟩
  have hPinv : ((P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = s • P₀inv := by
    have hmul : (s⁻¹ • P₀) * (s • P₀inv) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, hP₀]
    have hL : ((P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * (s⁻¹ • P₀) = 1 := by
      change ((P⁻¹ * P : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = 1
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [← Matrix.mul_one ((P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F), ← hmul,
      ← Matrix.mul_assoc, hL, Matrix.one_mul]
  refine ⟨P, fun M ↦ ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hPinv]
  change (s⁻¹ • P₀) * (M : Matrix (Fin 2) (Fin 2) F) * (s • P₀inv) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs0, one_smul]

/-- Conjugation to Riley normal form: over an algebraically closed field $F$, every irreducible
representation $\rho : G(q, p) \to \mathrm{SL}_2(F)$ is $\mathrm{SL}_2(F)$-conjugate to a Riley
pair $(G(m), H(m, u))$ with character coordinates $(m + m^{-1}, 2 - u)$ satisfying the
irreducibility nonvanishing condition $(y - 2)(2 + y - x^2) \neq 0$. -/
theorem exists_conj_riley_of_not_isReducible {q p : ℕ}
    (ρ : TwoBridgeGroup q p →* SL(2, F)) (hirr : ¬ Riley.IsReducibleSL2Rep ρ) :
    ∃ (P : SL(2, F)) (m : Fˣ) (u : F),
      P * ρ (genA q p) * P⁻¹ = Riley.rileyG m ∧
        P * ρ (genB q p) * P⁻¹ = Riley.rileyH m u ∧
        twoBridgeCharCoords ρ = ((m : F) + (↑m⁻¹ : F), 2 - u) ∧
        (2 - u - 2) * (2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2) ≠ 0 := by
  have hfam_irr : ¬ Riley.IsReducibleSL2Family ![ρ (genA q p), ρ (genB q p)] :=
    fun h ↦ hirr ((isReducibleSL2Rep_twoBridgeGroup_iff ρ).mpr h)
  set A : SL(2, F) := ρ (genA q p); set B : SL(2, F) := ρ (genB q p)
  have htr_eq : (B : Matrix (Fin 2) (Fin 2) F).trace = (A : Matrix (Fin 2) (Fin 2) F).trace :=
    sl2Char_genB_eq_genA ρ
  rcases exists_unit_add_inv_eq (A : Matrix (Fin 2) (Fin 2) F).trace with ⟨m, hm⟩
  have hm_mul : (m : F) * (↑m⁻¹ : F) = 1 := Units.mul_inv m
  rcases exists_eigenvector_sl2 A (m : F) (by rw [← hm]; linear_combination -hm_mul) with
    ⟨v₁, hv₁, hAv₁⟩
  rcases exists_eigenvector_sl2 B (↑m⁻¹ : F)
      (by rw [htr_eq, ← hm]; linear_combination -hm_mul) with ⟨v₂, hv₂, hBv₂⟩
  let Q₀ : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
  have hQ₀_det : Q₀.det ≠ 0 := by
    simpa [Q₀, Matrix.det_fin_two, mul_comm (v₂ 0)] using
      det_ne_zero_of_not_isReducible_eigenvectors hfam_irr hv₁ hv₂ hAv₁ hBv₂
  let Q₀inv : Matrix (Fin 2) (Fin 2) F := Q₀.det⁻¹ • Q₀.adjugate
  have hQ₀_mul : Q₀inv * Q₀ = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hQ₀_det, one_smul]
  have hQ₀_mul' : Q₀ * Q₀inv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hQ₀_det, one_smul]
  let A' : Matrix (Fin 2) (Fin 2) F := Q₀inv * (A : Matrix (Fin 2) (Fin 2) F) * Q₀
  let B' : Matrix (Fin 2) (Fin 2) F := Q₀inv * (B : Matrix (Fin 2) (Fin 2) F) * Q₀
  have hQv1 : Q₀.mulVec ![1, 0] = v₁ :=
    funext fun i ↦ by fin_cases i <;> simp [Q₀, Matrix.mulVec, dotProduct]
  have hQv2 : Q₀.mulVec ![0, 1] = v₂ :=
    funext fun i ↦ by fin_cases i <;> simp [Q₀, Matrix.mulVec, dotProduct]
  have hA'_col0 : A'.mulVec ![1, 0] = (m : F) • ![1, 0] := by
    change (Q₀inv * (A : Matrix (Fin 2) (Fin 2) F) * Q₀).mulVec ![1, 0] = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv1, hAv₁, Matrix.mulVec_smul,
      ← hQv1, Matrix.mulVec_mulVec, hQ₀_mul, Matrix.one_mulVec]
  have hB'_col1 : B'.mulVec ![0, 1] = (↑m⁻¹ : F) • ![0, 1] := by
    change (Q₀inv * (B : Matrix (Fin 2) (Fin 2) F) * Q₀).mulVec ![0, 1] = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv2, hBv₂, Matrix.mulVec_smul,
      ← hQv2, Matrix.mulVec_mulVec, hQ₀_mul, Matrix.one_mulVec]
  have hA'00 : A' 0 0 = (m : F) := by simpa [Matrix.mulVec, dotProduct] using congr_fun hA'_col0 0
  have hA'10 : A' 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hA'_col0 1
  have hB'01 : B' 0 1 = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hB'_col1 0
  have hB'11 : B' 1 1 = (↑m⁻¹ : F) := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hB'_col1 1
  have hdetQ : Q₀inv.det * Q₀.det = 1 := by rw [← Matrix.det_mul, hQ₀_mul, Matrix.det_one]
  have hA'11 : A' 1 1 = (↑m⁻¹ : F) := by
    have hd : A'.det = 1 := by simp only [A', Matrix.det_mul, A.2, mul_one]; exact hdetQ
    rw [Matrix.det_fin_two, hA'00, hA'10, mul_zero, sub_zero] at hd
    exact mul_left_cancel₀ (Units.ne_zero m) (by rw [hd, hm_mul])
  have hB'00 : B' 0 0 = (m : F) := by
    have hd : B'.det = 1 := by simp only [B', Matrix.det_mul, B.2, mul_one]; exact hdetQ
    rw [Matrix.det_fin_two, hB'11, hB'01, zero_mul, sub_zero] at hd
    exact mul_right_cancel₀ (Units.ne_zero m⁻¹) (by rw [hd, hm_mul])
  set α : F := A' 0 1; set β : F := B' 1 0
  have hα : α ≠ 0 := by
    intro hα0; apply hfam_irr; rw [Riley.isReducibleSL2Family_iff]
    refine ⟨v₂, hv₂, fun i ↦ ?_⟩; fin_cases i
    · refine ⟨(↑m⁻¹ : F), ?_⟩
      have hA'e2 : A'.mulVec ![0, 1] = (↑m⁻¹ : F) • ![0, 1] := funext fun k ↦ by
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, hA'11, show A' 0 1 = 0 from hα0]
      have h1 := congr_arg (fun w ↦ Q₀.mulVec w) hA'e2
      rw [Matrix.mulVec_smul, hQv2, Matrix.mulVec_mulVec,
        show Q₀ * A' = (A : Matrix (Fin 2) (Fin 2) F) * Q₀ by
          simp only [A', ← Matrix.mul_assoc, hQ₀_mul', Matrix.one_mul],
        ← Matrix.mulVec_mulVec, hQv2] at h1
      simpa using h1
    · exact ⟨(↑m⁻¹ : F), by simpa using hBv₂⟩
  let D : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 0], ![0, α]]
  let Dinv : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 0], ![0, α⁻¹]]
  have hD_mul : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hα]
  have hP₀ : (D * Q₀inv) * (Q₀ * Dinv) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₀inv, hQ₀_mul, Matrix.one_mul, hD_mul]
  rcases exists_sl2_conj_of_inv_matrix (D * Q₀inv) (Q₀ * Dinv) hP₀ with ⟨P, hP⟩
  have hαm : α * (m : F)⁻¹ * α⁻¹ = (m : F)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ hα, one_mul]
  have hconjA : P * A * P⁻¹ = Riley.rileyG m := by
    ext i j
    rw [show ((P * A * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = D * A' * Dinv by
      rw [hP A]; simp only [A', Matrix.mul_assoc]]
    fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hA'00, hA'10,
        hA'11, show A' 0 1 = α from rfl, mul_inv_cancel₀ hα, hαm]
  have hconjB : P * B * P⁻¹ = Riley.rileyH m (α * β) := by
    ext i j
    rw [show ((P * B * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = D * B' * Dinv by
      rw [hP B]; simp only [B', Matrix.mul_assoc]]
    fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hB'00, hB'01,
        hB'11, show B' 1 0 = β from rfl, hαm]
  set u : F := α * β
  have hcoords : twoBridgeCharCoords ρ = ((m : F) + (↑m⁻¹ : F), 2 - u) := by
    rw [← twoBridgeCharCoords_conj P ρ]
    have hriley := twoBridgeCharCoords_riley ((MulAut.conj P).toMonoidHom.comp ρ) m u hconjA hconjB
    exact Prod.ext hriley.1 hriley.2.2.1
  have hne : (2 - u - 2) * (2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2) ≠ 0 := by
    intro h0
    have hprod : u * (((m : F) - (↑m⁻¹ : F)) ^ 2 + u) = 0 := by
      linear_combination h0 - 4 * u * hm_mul
    have hred_pair : Riley.IsReducibleSL2Family ![Riley.rileyG m, Riley.rileyH m u] :=
      (Riley.isReducibleSL2Family_rileyPair_iff m u).mpr (mul_eq_zero.mp hprod)
    have hfun : (fun i : Fin 2 ↦ P * (![A, B] i) * P⁻¹) =
        ![Riley.rileyG m, Riley.rileyH m u] := funext fun i ↦ by fin_cases i <;> assumption
    rw [← hfun, isReducibleSL2Family_conj P ![A, B]] at hred_pair; exact hfam_irr hred_pair
  exact ⟨P, m, u, hconjA, hconjB, hcoords, hne⟩

private lemma exists_trefoil_riley_of_curve {x y : F} (hcurve : x ^ 2 - y - 1 = 0) :
    ∃ (m : Fˣ) (ρ : TwoBridgeGroup 1 3 →* SL(2, F)),
      (m : F) + (↑m⁻¹ : F) = x ∧ ρ (genA 1 3) = Riley.rileyG m ∧
        ρ (genB 1 3) = Riley.rileyH m (2 - y) ∧ twoBridgeCharCoords ρ = (x, y) := by
  rcases exists_unit_add_inv_eq x with ⟨m, hm⟩
  have hφ : rileyPolyEval 1 3 m (2 - y) = 0 := by
    rw [rileyPolyEval_one_three]
    have hx2 : x ^ 2 = (m : F) ^ 2 + 2 + (↑m⁻¹ : F) ^ 2 := by
      rw [← hm]; linear_combination 2 * Units.mul_inv m
    linear_combination hcurve - hx2
  let ρ : TwoBridgeGroup 1 3 →* SL(2, F) :=
    rileyRep odd_one (by decide) (by decide) m (2 - y) hφ
  have hcoords := twoBridgeCharCoords_riley ρ m (2 - y) (rileyRep_genA _ _ _ _ _ _)
    (rileyRep_genB _ _ _ _ _ _)
  exact ⟨m, ρ, hm, rileyRep_genA _ _ _ _ _ _, rileyRep_genB _ _ _ _ _ _,
    Prod.ext (by rw [twoBridgeCharCoords_fst, hcoords.1, hm])
      (by rw [twoBridgeCharCoords_snd, hcoords.2.2.1]; ring)⟩

/-- Complete $\mathrm{SL}_2(F)$ character variety of the trefoil group $G(1, 3)$ over an
algebraically closed field $F$: $(x, y)$ occurs as `twoBridgeCharCoords ρ` if and only if
$(y - 2)(x^2 - y - 1) = 0$. -/
theorem mem_trefoilCharVariety_iff (x y : F) :
    (∃ ρ : TwoBridgeGroup 1 3 →* SL(2, F), twoBridgeCharCoords ρ = (x, y)) ↔
      (y - 2) * (x ^ 2 - y - 1) = 0 := by
  constructor
  · rintro ⟨ρ, hxy⟩
    by_cases hred : Riley.IsReducibleSL2Rep ρ
    · have hy : y = 2 := by
        rw [← show (twoBridgeCharCoords ρ).2 = y from congr_arg Prod.snd hxy,
          twoBridgeCharCoords_snd]
        exact twoBridgeCharCoords_of_isReducible ρ hred
      rw [hy, sub_self, zero_mul]
    · rcases exists_conj_riley_of_not_isReducible ρ hred with ⟨P, m, u, hA, hB, hcoords, _⟩
      rw [hxy] at hcoords; rcases Prod.mk.inj hcoords with ⟨rfl, rfl⟩
      have hbraid : Riley.rileyG m * Riley.rileyH m u * Riley.rileyG m =
          Riley.rileyH m u * Riley.rileyG m * Riley.rileyH m u := by
        simpa only [map_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          hA, hB] using congr_arg ((MulAut.conj P).toMonoidHom.comp ρ) trefoil_braid_rel
      have hu := (Riley.riley_braid_iff m u).mp hbraid
      rw [show ((m : F) + (↑m⁻¹ : F)) ^ 2 - (2 - u) - 1 = 0 by
        linear_combination hu + 2 * Units.mul_inv m, mul_zero]
  · intro heq
    rcases mul_eq_zero.mp heq with hy | hcurve
    · rcases exists_unit_add_inv_eq x with ⟨m, hm⟩
      let ρ : TwoBridgeGroup 1 3 →* SL(2, F) := lift (Riley.rileyG m) (Riley.rileyG m) (by
        rw [schubertWord_one_three, map_mul]; simp [mul_assoc])
      refine ⟨ρ, Prod.ext ?_ ?_⟩
      · simp only [twoBridgeCharCoords_fst, sl2Char, ρ, lift_genA, Riley.coe_rileyG,
          Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hm]
      · simp only [twoBridgeCharCoords_snd, sl2Char, map_mul, map_inv, ρ, lift_genA, lift_genB,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
          sub_eq_zero.mp hy]; norm_num
    · rcases exists_trefoil_riley_of_curve hcurve with ⟨_, ρ, _, _, _, hcoords⟩
      exact ⟨ρ, hcoords⟩

/-- Irreducible $\mathrm{SL}_2(F)$ character variety of the trefoil group $G(1, 3)$ over an
algebraically closed field $F$: $(x, y)$ occurs as `twoBridgeCharCoords ρ` for an irreducible
representation $\rho$ if and only if $(y - 2)(2 + y - x^2) \neq 0$ and $x^2 - y - 1 = 0$. -/
theorem mem_trefoilIrredCharVariety_iff (x y : F) :
    (∃ ρ : TwoBridgeGroup 1 3 →* SL(2, F),
        ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (x, y)) ↔
      (y - 2) * (2 + y - x ^ 2) ≠ 0 ∧ x ^ 2 - y - 1 = 0 := by
  constructor
  · rintro ⟨ρ, hirr, hxy⟩
    rcases exists_conj_riley_of_not_isReducible ρ hirr with ⟨_, m, u, _, _, hcoords, hne⟩
    rw [hxy] at hcoords; rcases Prod.mk.inj hcoords with ⟨rfl, rfl⟩
    have hvar := (mem_trefoilCharVariety_iff ((m : F) + (↑m⁻¹ : F)) (2 - u)).mp ⟨ρ, hxy⟩
    exact ⟨hne, (mul_eq_zero.mp hvar).resolve_left (left_ne_zero_of_mul hne)⟩
  · rintro ⟨hne, hcurve⟩
    rcases exists_trefoil_riley_of_curve hcurve with ⟨m, ρ, hm, hA, hB, hcoords⟩
    refine ⟨ρ, ?_, hcoords⟩
    rw [isReducibleSL2Rep_twoBridgeGroup_iff, hA, hB, Riley.isReducibleSL2Family_rileyPair_iff]
    intro hred
    have hmul : (m : F) * (↑m⁻¹ : F) = 1 := Units.mul_inv m
    have hx2 : x ^ 2 = (m : F) ^ 2 + 2 + (↑m⁻¹ : F) ^ 2 := by
      rw [← hm]; linear_combination 2 * hmul
    apply hne; linear_combination mul_eq_zero.mpr hred + (2 - y) * hx2 + 2 * (2 - y) * hmul

end IsAlgClosed

end TwoBridge

end KnotTheory
