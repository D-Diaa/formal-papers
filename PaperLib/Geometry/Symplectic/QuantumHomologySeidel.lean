module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.PotentialRing
public import PaperLib.Geometry.Symplectic.HamiltonianFloer
public import TauCeti.RingTheory.NovikovSeries.Multiplication

/-!
# Symplectic Gromov–Witten Invariants, Small Quantum Cohomology, and the Seidel Representation

This module develops symplectic Gromov–Witten correlators, the small quantum cohomology ring over
Novikov series, Frobenius pairing invariance, the explicit small quantum cohomology of
$\mathbb{CP}^1$ with invertible point class, Hamiltonian $S^2$-fibration clutching, and the Seidel
representation $\pi_1(\mathrm{Ham}(M, \omega)) \to \mathrm{QH}^*(M; \Lambda)^\times$ under standard
Lean axioms:

1. **Symplectic Gromov–Witten systems, fundamental-class/divisor laws, and WDVV splitting**:
   `PaperLib.Symplectic.SymplecticGWTensor` over curve-class groups $H$ with symplectic area
   $\omega \colon H \to \mathbb{R}$, first Chern number $c_1 \colon H \to \mathbb{Z}$, Poincaré
   metric $\eta$, Gromov-compactness Novikov finiteness, $S_3$-symmetric genus-$0$ three-point
   correlators, the fundamental-class identity $\mathrm{GW}_{A, 0, 3}(e_0, e_j, e_k) =
   \delta_{A, 0}\eta_{jk}$, and the Kontsevich–Manin genus-$0$ WDVV boundary splitting equation,
   together with iterated divisor-insertion scaling and virtual-dimension compatibility with
   `PaperLib.Symplectic.realCRIndexClosed`.
2. **Small quantum cohomology algebra over the Novikov ring and Frobenius structure**:
   `PaperLib.Symplectic.SmallQuantumCohomology` equipped with `CommRing` and
   `Algebra (NovikovSeries R H W.area)` instances proved directly from `wdvv_splitting` and
   `unit_three`, symmetric Poincaré pairing `quantumPoincarePairing` satisfying Frobenius
   associativity $\langle u \star v, w\rangle_\eta = \langle u, v \star w\rangle_\eta$, and
   classical degree-$0$ cup-product specialization.
3. **Explicit small quantum cohomology of $\mathbb{CP}^1$ and invertibility of the point class**:
   `PaperLib.Symplectic.cp1GWTensor` on $B = \mathrm{Fin}\,2$
   ($e_0 = [\mathbb{CP}^1]$, $e_1 = [\mathrm{pt}]$)
   with Poincaré pairing $\eta = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$
   and $\mathrm{GW}_{1, 0, 3}(\mathrm{pt}, \mathrm{pt}, \mathrm{pt}) = 1$, proving
   $[\mathrm{pt}] \star [\mathrm{pt}] = q \cdot 1$, `IsUnit (cp1PointClass R)` with explicit inverse
   $q^{-1} \cdot [\mathrm{pt}]$, and vanishing of the classical $d = 0$ square of $[\mathrm{pt}]$.
4. **Hamiltonian $S^2$-fibration clutching and the Seidel representation**:
   `PaperLib.Symplectic.HamiltonianSphereClutching` and `PaperLib.Symplectic.SeidelRepresentation`,
   constructing the multiplicative group homomorphism
   `seidelUnitsHom : G →* (SmallQuantumCohomology W)ˣ`, its induced Floer homology automorphisms
   via `PaperLib.Symplectic.PSSComparison`, and an explicit nontrivial infinite-order Seidel
   representation on `SmallQuantumCohomology (cp1GWTensor R)`.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace PaperLib.Symplectic

open PaperLib.AlgebraicGeometry TauCeti

/-! ### 1. Symplectic Gromov–Witten Correlators and Genus-Zero WDVV Splitting -/

section SymplecticGWTensor

/-- A **symplectic Gromov–Witten system** over a commutative ring $R$, curve-class group $H$, and
finite cohomology basis `B`: packages symplectic area $\omega \colon H \to \mathbb{R}$, first Chern
number $c_1 \colon H \to \mathbb{Z}$, a Poincaré metric matrix $\eta$, a unit basis index `unitIdx`,
genus-$g$ $n$-pointed Gromov–Witten correlators $\mathrm{GW}_{A, g, n}$, Gromov-compactness Novikov
finiteness, $S_3$-symmetry and fundamental-class axioms in $(g, n) = (0, 3)$, and the genus-$0$
WDVV boundary-splitting equation in $\mathrm{Nov}_R(H, \omega)$. -/
structure SymplecticGWTensor (R H B : Type*) [CommRing R] [AddCommGroup H] [DecidableEq H]
    [Fintype B] [DecidableEq B] where
  /-- Symplectic area homomorphism $\omega \colon H \to \mathbb{R}$ on spherical/curve classes. -/
  area : H →+ ℝ
  /-- First Chern number homomorphism $c_1 \colon H \to \mathbb{Z}$ on spherical/curve classes. -/
  chern : H →+ ℤ
  /-- Classical Poincaré intersection pairing matrix $\eta \in \mathrm{Mat}_{B \times B}(R)$. -/
  metric : Matrix B B R
  /-- Symmetry and unimodularity (`IsUnit metric.det`) of `metric`. -/
  isPoincare : IsPoincareMetric metric
  /-- Basis index representing the fundamental cohomology unit $1 \in H^0(M; R)$. -/
  unitIdx : B
  /-- Genus-$g$, $n$-pointed Gromov–Witten invariant
  $\mathrm{GW}_{A, g, n}(\alpha_1, \dots, \alpha_n)$. -/
  correlator : (g n : ℕ) → H → (Fin n → B) → R
  /-- Gromov energy positivity: nonzero correlators occur only on classes with $\omega(A) \ge 0$. -/
  effective_area : ∀ {g n : ℕ} {A : H} {α : Fin n → B},
    correlator g n A α ≠ 0 → 0 ≤ area A
  /-- Gromov compactness finiteness: below any area threshold $C$, only finitely many curve classes
  carry nonzero genus-$0$ three-point invariants. -/
  novikov_finite_three : ∀ (i j k : B) (C : ℝ),
    {A : H | correlator 0 3 A ![i, j, k] ≠ 0 ∧ area A < C}.Finite
  /-- Transposition symmetry in the first two marked points of genus-$0$ three-point invariants. -/
  comm_left_three : ∀ (A : H) (i j k : B),
    correlator 0 3 A ![i, j, k] = correlator 0 3 A ![j, i, k]
  /-- Transposition symmetry in the last two marked points of genus-$0$ three-point invariants. -/
  comm_right_three : ∀ (A : H) (i j k : B),
    correlator 0 3 A ![i, j, k] = correlator 0 3 A ![i, k, j]
  /-- Fundamental-class (point-mapping) axiom: $\mathrm{GW}_{A, 0, 3}(e_0, e_j, e_k) =
  \delta_{A, 0} \eta_{jk}$. -/
  unit_three : ∀ (A : H) (j k : B),
    correlator 0 3 A ![unitIdx, j, k] = if A = 0 then metric j k else 0
  /-- Kontsevich–Manin genus-$0$ WDVV boundary splitting identity in `NovikovSeries R H area`. -/
  wdvv_splitting : ∀ (i j k l : B),
    ∑ p : B, ∑ q : B,
      (⟨fun A ↦ correlator 0 3 A ![i, j, p], novikov_finite_three i j p⟩ :
          NovikovSeries R H area) *
        NovikovSeries.single 0 (metric⁻¹ p q) *
        (⟨fun A ↦ correlator 0 3 A ![q, k, l], novikov_finite_three q k l⟩ :
          NovikovSeries R H area) =
    ∑ p : B, ∑ q : B,
      (⟨fun A ↦ correlator 0 3 A ![j, k, p], novikov_finite_three j k p⟩ :
          NovikovSeries R H area) *
        NovikovSeries.single 0 (metric⁻¹ p q) *
        (⟨fun A ↦ correlator 0 3 A ![q, i, l], novikov_finite_three q i l⟩ :
          NovikovSeries R H area)

namespace SymplecticGWTensor

variable {R H B : Type*} [CommRing R] [AddCommGroup H] [DecidableEq H] [Fintype B] [DecidableEq B]
  (W : SymplecticGWTensor R H B)

private lemma single_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, NovikovSeries.single (N := W.area) 0 (f i)) =
      NovikovSeries.single 0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, NovikovSeries.single_add, ih]

/-- Every curve class of strictly negative symplectic area has vanishing Gromov–Witten invariants
in all genera and all numbers of marked points. -/
theorem correlator_eq_zero_of_area_lt_zero {g n : ℕ} {A : H} (hA : W.area A < 0)
    (α : Fin n → B) : W.correlator g n A α = 0 := by
  by_contra hne
  exact (W.effective_area hne).not_gt hA

/-- Outer transposition symmetry $\mathrm{GW}_{A, 0, 3}(i, j, k) = \mathrm{GW}_{A, 0, 3}(k, j, i)$.
-/
theorem comm_outer_three (A : H) (i j k : B) :
    W.correlator 0 3 A ![i, j, k] = W.correlator 0 3 A ![k, j, i] := by
  rw [W.comm_left_three, W.comm_right_three, W.comm_left_three]

/-- Real virtual-dimension identity for $(g, n)$-pointed Gromov–Witten moduli spaces in a target of
complex dimension $d$: $2\,\mathrm{vdim}_{\mathbb{C}}\,\overline{\mathcal{M}}_{g, n}(M, A) =
\mathrm{ind}_{\mathbb{R}}(D_A) + (6g - 6 + 2n)$. -/
theorem two_mul_expectedVirtualDim_eq_realCRIndexClosed (d g n : ℕ) (A : H) :
    2 * expectedVirtualDim (d : ℤ) (g : ℤ) (n : ℤ) (W.chern A) =
      realCRIndexClosed d g (W.chern A) + (6 * (g : ℤ) - 6 + 2 * (n : ℤ)) :=
  (realCRIndexClosed_add_autDim_eq_two_mul_expectedVirtualDim d g (n : ℤ) (W.chern A)).symm

/-- **Iterated divisor-insertion law**: if inserting a degree-$2$ divisor class $D$ multiplies an
$n$-pointed curve-class-$A$ invariant by $\langle D, A\rangle \in R$ at every step, inserting $m$
copies of $D$ multiplies the base invariant by $\langle D, A\rangle^m$. -/
theorem iterated_divisor_insertion {F : ℕ → R} {dA : R}
    (hdiv : ∀ m : ℕ, F (m + 1) = dA * F m) (m : ℕ) :
    F m = dA ^ m * F 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hdiv m, ih, pow_succ']
    ring

/-- Genus-$0$ three-point Novikov generating series
$C_{ijk}^W = \sum_{A \in H} \mathrm{GW}_{A, 0, 3}(e_i, e_j, e_k)\, e^A \in
\mathrm{Nov}_R(H, \omega)$. -/
def gwNovikovTensor (i j k : B) : NovikovSeries R H W.area :=
  ⟨fun A ↦ W.correlator 0 3 A ![i, j, k], W.novikov_finite_three i j k⟩

/-- Coefficient evaluation of `gwNovikovTensor` at curve class $A \in H$. -/
@[simp]
theorem coeff_gwNovikovTensor (i j k : B) (A : H) :
    (W.gwNovikovTensor i j k).coeff A = W.correlator 0 3 A ![i, j, k] := by rfl

/-- Left transposition symmetry of `gwNovikovTensor`. -/
theorem gwNovikovTensor_comm_left (i j k : B) :
    W.gwNovikovTensor i j k = W.gwNovikovTensor j i k := by
  ext A; exact W.comm_left_three A i j k

/-- Right transposition symmetry of `gwNovikovTensor`. -/
theorem gwNovikovTensor_comm_right (i j k : B) :
    W.gwNovikovTensor i j k = W.gwNovikovTensor i k j := by
  ext A; exact W.comm_right_three A i j k

/-- Outer transposition symmetry of `gwNovikovTensor`. -/
theorem gwNovikovTensor_comm_outer (i j k : B) :
    W.gwNovikovTensor i j k = W.gwNovikovTensor k j i := by
  ext A; exact W.comm_outer_three A i j k

/-- Fundamental-class evaluation of `gwNovikovTensor` at `W.unitIdx`. -/
@[simp]
theorem gwNovikovTensor_unitIdx (j k : B) :
    W.gwNovikovTensor W.unitIdx j k = NovikovSeries.single 0 (W.metric j k) := by
  ext A
  rw [coeff_gwNovikovTensor, W.unit_three, NovikovSeries.coeff_single]
  by_cases hA : A = 0 <;> simp [hA]

/-- Small quantum structure constants
$Q^m_{ij} = \sum_{k \in B} C_{ijk}^W \, (\eta^{-1})_{km} \in \mathrm{Nov}_R(H, \omega)$. -/
def quantumStructureSeries (i j m : B) : NovikovSeries R H W.area :=
  ∑ k : B, W.gwNovikovTensor i j k * NovikovSeries.single 0 (W.metric⁻¹ k m)

/-- Symmetry $Q^m_{ij} = Q^m_{ji}$ of the small quantum structure series. -/
theorem quantumStructureSeries_comm (i j m : B) :
    W.quantumStructureSeries i j m = W.quantumStructureSeries j i m :=
  Finset.sum_congr rfl fun k _ ↦ by rw [W.gwNovikovTensor_comm_left i j k]

/-- Evaluating `quantumStructureSeries` on `W.unitIdx` yields the Kronecker delta
`if j = m then 1 else 0`. -/
theorem quantumStructureSeries_unitIdx_left (j m : B) :
    W.quantumStructureSeries W.unitIdx j m = if j = m then 1 else 0 := by
  calc
    W.quantumStructureSeries W.unitIdx j m
        = ∑ k : B, NovikovSeries.single (N := W.area) 0 (W.metric j k * W.metric⁻¹ k m) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [gwNovikovTensor_unitIdx, NovikovSeries.single_mul_single, add_zero]
    _ = NovikovSeries.single 0 (∑ k : B, W.metric j k * W.metric⁻¹ k m) :=
          SymplecticGWTensor.single_sum W Finset.univ fun k ↦ W.metric j k * W.metric⁻¹ k m
    _ = NovikovSeries.single 0 ((W.metric * W.metric⁻¹) j m) := by rw [Matrix.mul_apply]
    _ = NovikovSeries.single 0 ((1 : Matrix B B R) j m) := by rw [W.isPoincare.mul_nonsing_inv]
    _ = if j = m then 1 else 0 := by
          by_cases hjm : j = m
          · subst hjm; simp
          · simp [hjm, Matrix.one_apply_ne hjm]

end SymplecticGWTensor

end SymplecticGWTensor

/-! ### 2. Small Quantum Cohomology Ring and Frobenius Pairing -/

section SmallQuantumCohomology

/-- **Small quantum cohomology** $\mathrm{QH}^*(M; \mathrm{Nov}_R(H, \omega))$ attached to a
`SymplecticGWTensor W`, represented in the basis `B` as coordinate vectors
`B → NovikovSeries R H W.area`. -/
structure SmallQuantumCohomology {R H B : Type*} [CommRing R] [AddCommGroup H] [DecidableEq H]
    [Fintype B] [DecidableEq B] (W : SymplecticGWTensor R H B) where
  /-- Construct a quantum cohomology element from Novikov coordinates on `B`. -/
  ofCoord ::
  /-- Underlying coordinate vector `B → NovikovSeries R H W.area`. -/
  toCoord : B → NovikovSeries R H W.area

namespace SmallQuantumCohomology

variable {R H B : Type*} [CommRing R] [AddCommGroup H] [DecidableEq H] [Fintype B] [DecidableEq B]
  {W : SymplecticGWTensor R H B}

/-- Coordinatewise extensionality for `SmallQuantumCohomology W`. -/
theorem coord_ext {u v : SmallQuantumCohomology W} (h : ∀ b : B, u.toCoord b = v.toCoord b) :
    u = v := by
  cases u; cases v; simp only [ofCoord.injEq]; exact funext h

/-- Basis vector $e_b \in \mathrm{QH}^*(W)$ corresponding to $b \in B$. -/
def basisClass (W : SymplecticGWTensor R H B) (b : B) : SmallQuantumCohomology W :=
  ⟨Pi.single b 1⟩

instance instZero : Zero (SmallQuantumCohomology W) := ⟨⟨0⟩⟩
instance instOne : One (SmallQuantumCohomology W) := ⟨basisClass W W.unitIdx⟩
instance instAdd : Add (SmallQuantumCohomology W) := ⟨fun u v ↦ ⟨u.toCoord + v.toCoord⟩⟩
instance instNeg : Neg (SmallQuantumCohomology W) := ⟨fun u ↦ ⟨-u.toCoord⟩⟩
instance instSub : Sub (SmallQuantumCohomology W) := ⟨fun u v ↦ ⟨u.toCoord - v.toCoord⟩⟩
instance instSMulNovikov :
    SMul (NovikovSeries R H W.area) (SmallQuantumCohomology W) :=
  ⟨fun c u ↦ ⟨c • u.toCoord⟩⟩
instance instSMulBase : SMul R (SmallQuantumCohomology W) :=
  ⟨fun r u ↦ ⟨r • u.toCoord⟩⟩

/-- Small quantum product $u \star v$ defined by
$(u \star v)_m = \sum_{i, j \in B} u_i \, v_j \, Q^m_{ij}$. -/
instance instMul : Mul (SmallQuantumCohomology W) where
  mul u v := ⟨fun m ↦
    ∑ i : B, ∑ j : B, u.toCoord i * v.toCoord j * W.quantumStructureSeries i j m⟩

@[simp]
theorem zero_toCoord : (0 : SmallQuantumCohomology W).toCoord = 0 := by rfl

@[simp]
theorem one_toCoord : (1 : SmallQuantumCohomology W).toCoord = Pi.single W.unitIdx 1 := by rfl

@[simp]
theorem add_toCoord (u v : SmallQuantumCohomology W) :
    (u + v).toCoord = u.toCoord + v.toCoord := by rfl

@[simp]
theorem neg_toCoord (u : SmallQuantumCohomology W) : (-u).toCoord = -u.toCoord := by rfl

@[simp]
theorem sub_toCoord (u v : SmallQuantumCohomology W) :
    (u - v).toCoord = u.toCoord - v.toCoord := by rfl

@[simp]
theorem smul_toCoord (c : NovikovSeries R H W.area) (u : SmallQuantumCohomology W) :
    (c • u).toCoord = c • u.toCoord := by rfl

@[simp]
theorem base_smul_toCoord (r : R) (u : SmallQuantumCohomology W) :
    (r • u).toCoord = r • u.toCoord := by rfl

@[simp]
theorem mul_toCoord (u v : SmallQuantumCohomology W) (m : B) :
    (u * v).toCoord m =
      ∑ i : B, ∑ j : B, u.toCoord i * v.toCoord j * W.quantumStructureSeries i j m := by rfl

/-- Coordinate expansion of the basis product `basisClass W i * basisClass W j`. -/
theorem basisClass_mul_toCoord (i j m : B) :
    (basisClass W i * basisClass W j).toCoord m = W.quantumStructureSeries i j m := by
  rw [mul_toCoord, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [basisClass]
    · intro b _ hbj; simp [basisClass, Pi.single_eq_of_ne hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ ↦ by simp [basisClass, Pi.single_eq_of_ne hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Scalar-extended Novikov Poincaré pairing
$\langle u, v \rangle_\eta = \sum_{i, j \in B} \eta_{ij}\, u_i\, v_j \in \mathrm{Nov}_R(H, \omega)$.
-/
def quantumPoincarePairing (u v : SmallQuantumCohomology W) : NovikovSeries R H W.area :=
  ∑ i : B, ∑ j : B, NovikovSeries.single 0 (W.metric i j) * u.toCoord i * v.toCoord j

/-- Symmetry $\langle u, v \rangle_\eta = \langle v, u \rangle_\eta$ of the quantum Poincaré
pairing. -/
theorem quantumPoincarePairing_comm (u v : SmallQuantumCohomology W) :
    quantumPoincarePairing u v = quantumPoincarePairing v u := by
  rw [quantumPoincarePairing, quantumPoincarePairing, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : W.metric j i = W.metric i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun W.isPoincare.isSymm i) j
  rw [hij]
  ring

/-- Contraction of `quantumStructureSeries` with `W.metric` recovers `gwNovikovTensor`. -/
theorem sum_quantumStructureSeries_mul_metric (i j l : B) :
    (∑ m : B, W.quantumStructureSeries i j m * NovikovSeries.single 0 (W.metric m l)) =
      W.gwNovikovTensor i j l := by
  calc
    (∑ m : B, W.quantumStructureSeries i j m * NovikovSeries.single 0 (W.metric m l))
        = ∑ k : B, W.gwNovikovTensor i j k *
            ∑ m : B, NovikovSeries.single 0 (W.metric⁻¹ k m * W.metric m l) := by
          simp_rw [SymplecticGWTensor.quantumStructureSeries, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_assoc, NovikovSeries.single_mul_single, add_zero]
    _ = ∑ k : B, W.gwNovikovTensor i j k *
          NovikovSeries.single 0 ((W.metric⁻¹ * W.metric) k l) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [SymplecticGWTensor.single_sum W Finset.univ fun m ↦ W.metric⁻¹ k m * W.metric m l,
            Matrix.mul_apply]
    _ = ∑ k : B, W.gwNovikovTensor i j k * NovikovSeries.single 0 ((1 : Matrix B B R) k l) := by
          rw [W.isPoincare.nonsing_inv_mul]
    _ = W.gwNovikovTensor i j l := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro k _ hkl; simp [Matrix.one_apply_ne hkl]
          · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Quantum Poincaré pairing against every basis element uniquely determines a class in
`SmallQuantumCohomology W`. -/
theorem eq_of_forall_pairing_basisClass_right {u v : SmallQuantumCohomology W}
    (h : ∀ l : B, quantumPoincarePairing u (basisClass W l) =
      quantumPoincarePairing v (basisClass W l)) : u = v := by
  refine coord_ext fun m ↦ ?_
  have hl : ∀ l : B, (∑ i : B, u.toCoord i * NovikovSeries.single 0 (W.metric i l)) =
      ∑ i : B, v.toCoord i * NovikovSeries.single 0 (W.metric i l) := by
    intro l
    have hl0 := h l
    have hexp : ∀ x : SmallQuantumCohomology W,
        quantumPoincarePairing x (basisClass W l) =
          ∑ i : B, x.toCoord i * NovikovSeries.single 0 (W.metric i l) := fun x ↦ by
      rw [quantumPoincarePairing]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · simp [basisClass, mul_comm]
      · intro j _ hjl; simp [basisClass, Pi.single_eq_of_ne hjl]
      · intro hl'; exact absurd (Finset.mem_univ l) hl'
    rwa [hexp u, hexp v] at hl0
  have hinv : ∀ x : SmallQuantumCohomology W,
      (∑ l : B, (∑ i : B, x.toCoord i * NovikovSeries.single 0 (W.metric i l)) *
        NovikovSeries.single 0 (W.metric⁻¹ l m)) = x.toCoord m := fun x ↦ by
    calc
      (∑ l : B, (∑ i : B, x.toCoord i * NovikovSeries.single 0 (W.metric i l)) *
          NovikovSeries.single 0 (W.metric⁻¹ l m))
          = ∑ i : B, x.toCoord i *
              ∑ l : B, NovikovSeries.single 0 (W.metric i l * W.metric⁻¹ l m) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_assoc, NovikovSeries.single_mul_single, add_zero]
      _ = ∑ i : B, x.toCoord i * NovikovSeries.single 0 ((W.metric * W.metric⁻¹) i m) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [SymplecticGWTensor.single_sum W Finset.univ fun l ↦ W.metric i l * W.metric⁻¹ l m,
              Matrix.mul_apply]
      _ = x.toCoord m := by
            rw [W.isPoincare.mul_nonsing_inv, Finset.sum_eq_single m]
            · simp
            · intro i _ him; simp [Matrix.one_apply_ne him]
            · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [← hinv u, ← hinv v]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hl l]

/-- Associativity of the small quantum product on basis elements, deduced from genus-$0$ WDVV
splitting and nondegeneracy of the Poincaré metric. -/
theorem basisClass_mul_assoc (i j k : B) :
    (basisClass W i * basisClass W j) * basisClass W k =
      basisClass W i * (basisClass W j * basisClass W k) := by
  have hcomm_right : basisClass W i * (basisClass W j * basisClass W k) =
      (basisClass W j * basisClass W k) * basisClass W i := by
    refine coord_ext fun m ↦ ?_
    rw [mul_toCoord, mul_toCoord, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [W.quantumStructureSeries_comm b a m]
    ring
  rw [hcomm_right]
  refine eq_of_forall_pairing_basisClass_right fun l ↦ ?_
  have htriple : ∀ a b c : B,
      quantumPoincarePairing ((basisClass W a * basisClass W b) * basisClass W c)
        (basisClass W l) =
      ∑ p : B, ∑ q : B, W.gwNovikovTensor a b p *
        NovikovSeries.single 0 (W.metric⁻¹ p q) * W.gwNovikovTensor q c l := by
    intro a b c
    calc
      quantumPoincarePairing ((basisClass W a * basisClass W b) * basisClass W c) (basisClass W l)
          = ∑ m : B, ((basisClass W a * basisClass W b) * basisClass W c).toCoord m *
              NovikovSeries.single 0 (W.metric m l) := by
            rw [quantumPoincarePairing]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_eq_single l]
            · simp [basisClass, mul_comm]
            · intro r _ hrl; simp [basisClass, Pi.single_eq_of_ne hrl]
            · intro hl; exact absurd (Finset.mem_univ l) hl
      _ = ∑ m : B, (∑ q : B, W.quantumStructureSeries a b q * W.quantumStructureSeries q c m) *
            NovikovSeries.single 0 (W.metric m l) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            congr 1
            rw [mul_toCoord]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single c]
            · rw [basisClass_mul_toCoord]; simp [basisClass]
            · intro r _ hrc; simp [basisClass, Pi.single_eq_of_ne hrc]
            · intro hc; exact absurd (Finset.mem_univ c) hc
      _ = ∑ q : B, W.quantumStructureSeries a b q *
            ∑ m : B, W.quantumStructureSeries q c m * NovikovSeries.single 0 (W.metric m l) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]; simp_rw [mul_assoc]
      _ = ∑ p : B, ∑ q : B, W.gwNovikovTensor a b p *
            NovikovSeries.single 0 (W.metric⁻¹ p q) * W.gwNovikovTensor q c l := by
            simp_rw [sum_quantumStructureSeries_mul_metric,
              SymplecticGWTensor.quantumStructureSeries, Finset.sum_mul]
            rw [Finset.sum_comm]
  rw [htriple i j k, htriple j k i]
  exact W.wdvv_splitting i j k l

/-- **Commutative ring structure on small quantum cohomology**
$\mathrm{QH}^*(M; \mathrm{Nov}_R(H, \omega))$, proved from genus-$0$ WDVV boundary splitting and the
fundamental-class axiom. -/
instance instCommRing : CommRing (SmallQuantumCohomology W) where
  add_assoc _ _ _ := coord_ext fun m ↦ add_assoc _ _ _
  zero_add _ := coord_ext fun m ↦ zero_add _
  add_zero _ := coord_ext fun m ↦ add_zero _
  nsmul n u := ⟨n • u.toCoord⟩
  nsmul_zero _ := coord_ext fun m ↦ zero_smul ℕ _
  nsmul_succ n u := coord_ext fun m ↦ succ_nsmul (u.toCoord m) n
  zsmul n u := ⟨n • u.toCoord⟩
  zsmul_zero' _ := coord_ext fun m ↦ zero_smul ℤ _
  zsmul_succ' n u := coord_ext fun m ↦ SubNegMonoid.zsmul_succ' n (u.toCoord m)
  zsmul_neg' n u := coord_ext fun m ↦ SubNegMonoid.zsmul_neg' n (u.toCoord m)
  neg_add_cancel u := coord_ext fun m ↦ neg_add_cancel (u.toCoord m)
  add_comm _ _ := coord_ext fun m ↦ add_comm _ _
  sub_eq_add_neg _ _ := coord_ext fun m ↦ sub_eq_add_neg _ _
  left_distrib u v w := coord_ext fun m ↦ by
    simp only [mul_toCoord, add_toCoord, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  right_distrib u v w := coord_ext fun m ↦ by
    simp only [mul_toCoord, add_toCoord, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  zero_mul u := coord_ext fun m ↦ by simp [mul_toCoord]
  mul_zero u := coord_ext fun m ↦ by simp [mul_toCoord]
  one_mul u := coord_ext fun m ↦ by
    rw [mul_toCoord, Finset.sum_eq_single W.unitIdx]
    · simp only [one_toCoord, Pi.single_eq_same, one_mul, W.quantumStructureSeries_unitIdx_left]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [one_toCoord, Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (Finset.mem_univ W.unitIdx) h0
  mul_one u := coord_ext fun m ↦ by
    rw [mul_toCoord]
    have hsum : (∑ i : B, ∑ j : B, u.toCoord i * (1 : SmallQuantumCohomology W).toCoord j *
        W.quantumStructureSeries i j m) =
        ∑ i : B, u.toCoord i * if i = m then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single W.unitIdx]
      · simp only [one_toCoord, Pi.single_eq_same, mul_one, W.quantumStructureSeries_comm i,
          W.quantumStructureSeries_unitIdx_left]
      · intro j _ hj; simp [one_toCoord, Pi.single_eq_of_ne hj]
      · intro h0; exact absurd (Finset.mem_univ W.unitIdx) h0
    rw [hsum, Finset.sum_eq_single m]
    · simp
    · intro i _ him; simp [him]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  mul_comm u v := coord_ext fun m ↦ by
    simp only [mul_toCoord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [W.quantumStructureSeries_comm j i m, mul_comm (u.toCoord i) (v.toCoord j)]
  mul_assoc u v w := coord_ext fun m ↦ by
    have hbasis : ∀ i j k : B,
        (∑ q : B, W.quantumStructureSeries i j q * W.quantumStructureSeries q k m) =
          ∑ q : B, W.quantumStructureSeries j k q * W.quantumStructureSeries i q m := by
      intro i j k
      have hb := congrFun (congrArg toCoord (basisClass_mul_assoc (W := W) i j k)) m
      have hlhs : ((basisClass W i * basisClass W j) * basisClass W k).toCoord m =
          ∑ q : B, W.quantumStructureSeries i j q * W.quantumStructureSeries q k m := by
        rw [mul_toCoord]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [basisClass_mul_toCoord]; simp [basisClass]
        · intro r _ hrk; simp [basisClass, Pi.single_eq_of_ne hrk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hrhs : (basisClass W i * (basisClass W j * basisClass W k)).toCoord m =
          ∑ q : B, W.quantumStructureSeries j k q * W.quantumStructureSeries i q m := by
        rw [mul_toCoord, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [basisClass_mul_toCoord]; simp [basisClass]
        · intro r _ hri; exact Finset.sum_eq_zero fun q _ ↦ by
            simp [basisClass, Pi.single_eq_of_ne hri]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hlhs, hrhs] at hb
    calc
      ((u * v) * w).toCoord m
          = ∑ i : B, ∑ j : B, ∑ k : B, u.toCoord j * v.toCoord k * w.toCoord i *
              ∑ q : B, W.quantumStructureSeries j k q * W.quantumStructureSeries q i m := by
            rw [mul_toCoord]
            simp_rw [mul_toCoord, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ i : B, ∑ j : B, ∑ k : B, u.toCoord j * v.toCoord k * w.toCoord i *
            ∑ q : B, W.quantumStructureSeries k i q * W.quantumStructureSeries j q m := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ by rw [hbasis j k i]
      _ = ∑ j : B, ∑ k : B, ∑ i : B, u.toCoord j * v.toCoord k * w.toCoord i *
            ∑ q : B, W.quantumStructureSeries k i q * W.quantumStructureSeries j q m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
      _ = (u * (v * w)).toCoord m := by
            rw [mul_toCoord]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.mul_sum]
            symm
            simp_rw [mul_toCoord, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

instance instModuleNovikov :
    Module (NovikovSeries R H W.area) (SmallQuantumCohomology W) where
  one_smul u := coord_ext fun m ↦ by simp
  mul_smul c₁ c₂ u := coord_ext fun m ↦ by simp; ring
  smul_zero c := coord_ext fun _ ↦ by simp
  smul_add c u v := coord_ext fun m ↦ by simp; ring
  add_smul c₁ c₂ u := coord_ext fun m ↦ by simp; ring
  zero_smul u := coord_ext fun m ↦ by simp

/-- **Novikov algebra structure on `SmallQuantumCohomology W`**. -/
instance instAlgebraNovikov :
    Algebra (NovikovSeries R H W.area) (SmallQuantumCohomology W) :=
  Algebra.ofModule
    (fun c u v ↦ coord_ext fun m ↦ by
      simp only [mul_toCoord, smul_toCoord, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun c u v ↦ coord_ext fun m ↦ by
      simp only [mul_toCoord, smul_toCoord, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

instance instModuleBase : Module R (SmallQuantumCohomology W) where
  one_smul u := coord_ext fun m ↦ by simp
  mul_smul r₁ r₂ u := coord_ext fun m ↦ by simp [mul_smul]
  smul_zero r := coord_ext fun _ ↦ by simp
  smul_add r u v := coord_ext fun m ↦ by simp
  add_smul r₁ r₂ u := coord_ext fun m ↦ by simp [add_smul]
  zero_smul u := coord_ext fun m ↦ by simp

/-- **Base-ring $R$-algebra structure on `SmallQuantumCohomology W`**. -/
instance instAlgebraBase : Algebra R (SmallQuantumCohomology W) :=
  Algebra.ofModule
    (fun r u v ↦ coord_ext fun m ↦ by
      change ∑ i : B, ∑ j : B, (r • u.toCoord i) * v.toCoord j * W.quantumStructureSeries i j m =
        r • ∑ i : B, ∑ j : B, u.toCoord i * v.toCoord j * W.quantumStructureSeries i j m
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← NovikovSeries.single_zero_mul_eq_smul, ← NovikovSeries.single_zero_mul_eq_smul]
      ring)
    (fun r u v ↦ coord_ext fun m ↦ by
      change ∑ i : B, ∑ j : B, u.toCoord i * (r • v.toCoord j) * W.quantumStructureSeries i j m =
        r • ∑ i : B, ∑ j : B, u.toCoord i * v.toCoord j * W.quantumStructureSeries i j m
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← NovikovSeries.single_zero_mul_eq_smul, ← NovikovSeries.single_zero_mul_eq_smul]
      ring)

private lemma quantumPoincarePairing_mul_left (u v w : SmallQuantumCohomology W) :
    quantumPoincarePairing (u * v) w =
      ∑ l : B, ∑ i : B, ∑ j : B,
        u.toCoord i * v.toCoord j * w.toCoord l * W.gwNovikovTensor i j l := by
  rw [quantumPoincarePairing]
  simp_rw [mul_toCoord, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_quantumStructureSeries_mul_metric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Frobenius invariance of the quantum Poincaré pairing**:
$\langle u \star v, w \rangle_\eta = \langle u, v \star w \rangle_\eta$. -/
theorem quantumPoincarePairing_mul_assoc (u v w : SmallQuantumCohomology W) :
    quantumPoincarePairing (u * v) w = quantumPoincarePairing u (v * w) := by
  rw [quantumPoincarePairing_mul_left, quantumPoincarePairing_comm u (v * w),
    quantumPoincarePairing_mul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [W.gwNovikovTensor_comm_outer j l i, W.gwNovikovTensor_comm_right i l j,
    W.gwNovikovTensor_comm_left l i j, W.gwNovikovTensor_comm_right i l j]
  ring

end SmallQuantumCohomology

end SmallQuantumCohomology

/-! ### 3. Explicit Small Quantum Cohomology of $\mathbb{CP}^1$ -/

section CP1QuantumCohomology

/-- Classical Poincaré intersection pairing $\eta = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$ on $H^*(\mathbb{CP}^1; R) \simeq R \cdot [\mathbb{CP}^1] \oplus R \cdot
[\mathrm{pt}]$. -/
def cp1PoincareMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

private lemma cp1PoincareMatrix_mul_self (R : Type*) [CommRing R] :
    cp1PoincareMatrix R * cp1PoincareMatrix R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cp1PoincareMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `cp1PoincareMatrix R` is a symmetric unimodular Poincaré metric matrix. -/
theorem isPoincareMetric_cp1PoincareMatrix (R : Type*) [CommRing R] :
    IsPoincareMetric (cp1PoincareMatrix R) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
  rw [cp1PoincareMatrix, Matrix.det_fin_two]
  simp

private lemma cp1PoincareMatrix_inv (R : Type*) [CommRing R] :
    (cp1PoincareMatrix R)⁻¹ = cp1PoincareMatrix R :=
  Matrix.inv_eq_left_inv (cp1PoincareMatrix_mul_self R)

/-- Genus-$g$ $n$-pointed Gromov–Witten correlator of $\mathbb{CP}^1$ in curve degree $d \in
\mathbb{Z}$, recording the classical degree-$0$ cup-product pairing and the unique degree-$1$
rational line through three marked points ($\mathrm{GW}_{1, 0, 3}(\mathrm{pt}, \mathrm{pt},
\mathrm{pt}) = 1$). -/
def cp1Correlator (R : Type*) [CommRing R] : (g n : ℕ) → ℤ → (Fin n → Fin 2) → R
  | 0, 3, d, α =>
      if d = 0 then
        if (α 0).1 + (α 1).1 + (α 2).1 = 1 then 1 else 0
      else if d = 1 then
        if (α 0).1 + (α 1).1 + (α 2).1 = 3 then 1 else 0
      else 0
  | _, _, _, _ => 0

private lemma cp1_novikov_finite (R : Type*) [CommRing R] (i j k : Fin 2) (C : ℝ) :
    {d : ℤ | cp1Correlator R 0 3 d ![i, j, k] ≠ 0 ∧ Int.castAddHom ℝ d < C}.Finite := by
  refine (({0, 1} : Finset ℤ).finite_toSet).subset fun d hd ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  by_contra hnot
  rw [not_or] at hnot
  exact hd.1 (by simp [cp1Correlator, hnot.1, hnot.2])

private lemma cp1_gwSeries_eq (R : Type*) [CommRing R] (i j k : Fin 2) :
    (⟨fun d ↦ cp1Correlator R 0 3 d ![i, j, k], cp1_novikov_finite R i j k⟩ :
        NovikovSeries R ℤ (Int.castAddHom ℝ)) =
      if i.1 + j.1 + k.1 = 1 then 1
      else if i.1 + j.1 + k.1 = 3 then NovikovSeries.single 1 1
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  · ext d
    by_cases hd0 : d = 0
    · subst hd0; simp [cp1Correlator]
    · by_cases hd1 : d = 1
      · subst hd1; simp [cp1Correlator]
      · simp [cp1Correlator, hd0, hd1]

/-- Explicit `SymplecticGWTensor` of the complex projective line
$(\mathbb{CP}^1, \omega_{\mathrm{FS}})$ over any commutative ring $R$. -/
def cp1GWTensor (R : Type*) [CommRing R] : SymplecticGWTensor R ℤ (Fin 2) where
  area := Int.castAddHom ℝ
  chern := 2 • AddMonoidHom.id ℤ
  metric := cp1PoincareMatrix R
  isPoincare := isPoincareMetric_cp1PoincareMatrix R
  unitIdx := 0
  correlator := cp1Correlator R
  effective_area {g n d α} hne := by
    match g, n with
    | 0, 3 =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hd1 : d = 1
        · subst hd1; simp
        · exact absurd (by simp [cp1Correlator, hd0, hd1]) hne
    | g + 1, _ => exact absurd rfl hne
    | 0, 0 => exact absurd rfl hne
    | 0, 1 => exact absurd rfl hne
    | 0, 2 => exact absurd rfl hne
    | 0, n + 4 => exact absurd rfl hne
  novikov_finite_three := cp1_novikov_finite R
  comm_left_three d i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  comm_right_three d i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  unit_three d j k := by
    fin_cases j <;> fin_cases k <;> by_cases hd0 : d = 0 <;>
      simp [cp1Correlator, cp1PoincareMatrix, hd0]
  wdvv_splitting i j k l := by
    rw [cp1PoincareMatrix_inv]
    simp only [Fin.sum_univ_two, cp1_gwSeries_eq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [cp1PoincareMatrix]

@[simp]
theorem cp1GWTensor_unitIdx (R : Type*) [CommRing R] : (cp1GWTensor R).unitIdx = 0 := by rfl

@[simp]
theorem cp1GWTensor_metric (R : Type*) [CommRing R] :
    (cp1GWTensor R).metric = cp1PoincareMatrix R := by rfl

/-- The point cohomology class $[\mathrm{pt}] = e_1$ in
`SmallQuantumCohomology (cp1GWTensor R)`. -/
def cp1PointClass (R : Type*) [CommRing R] : SmallQuantumCohomology (cp1GWTensor R) :=
  SmallQuantumCohomology.basisClass (cp1GWTensor R) 1

/-- **Quantum relation $[\mathrm{pt}] \star [\mathrm{pt}] = q \cdot 1$ in
$\mathrm{QH}^*(\mathbb{CP}^1)$**, where $q = e^1 \in \mathrm{Nov}_R(\mathbb{Z}, \mathrm{id})$. -/
theorem cp1PointClass_sq_eq_novikovQ (R : Type*) [CommRing R] :
    cp1PointClass R * cp1PointClass R =
      (NovikovSeries.single (N := (cp1GWTensor R).area) (1 : ℤ) (1 : R)) • 1 := by
  refine SmallQuantumCohomology.coord_ext fun m ↦ ?_
  rw [cp1PointClass, SmallQuantumCohomology.basisClass_mul_toCoord,
    SymplecticGWTensor.quantumStructureSeries]
  have hinv : (cp1GWTensor R).metric⁻¹ = cp1PoincareMatrix R := cp1PoincareMatrix_inv R
  rw [hinv]
  have hgw : ∀ k : Fin 2, (cp1GWTensor R).gwNovikovTensor 1 1 k =
      if k = 1 then NovikovSeries.single 1 1 else 0 := by
    intro k
    change (⟨fun d ↦ cp1Correlator R 0 3 d ![1, 1, k], cp1_novikov_finite R 1 1 k⟩ :
      NovikovSeries R ℤ (Int.castAddHom ℝ)) = _
    rw [cp1_gwSeries_eq]
    fin_cases k <;> simp <;> rfl
  simp only [Fin.sum_univ_two, hgw, SmallQuantumCohomology.smul_toCoord,
    SmallQuantumCohomology.one_toCoord, cp1GWTensor_unitIdx, Pi.smul_apply, smul_eq_mul]
  fin_cases m <;> simp [cp1PoincareMatrix]

/-- **Quantum invertibility versus classical nilpotence on $\mathbb{CP}^1$**: in
`SmallQuantumCohomology (cp1GWTensor R)`, the point class `cp1PointClass R` is a multiplicative
unit with inverse $q^{-1} \cdot [\mathrm{pt}]$, whereas its classical $d = 0$ square vanishes in
every coordinate. -/
theorem isUnit_cp1PointClass_and_classical_sq_zero (R : Type*) [CommRing R] :
    (cp1PointClass R *
        ((NovikovSeries.single (N := (cp1GWTensor R).area) (-1 : ℤ) (1 : R)) • cp1PointClass R) =
          1 ∧
      IsUnit (cp1PointClass R)) ∧
    ∀ m : Fin 2, ((cp1PointClass R * cp1PointClass R).toCoord m).coeff 0 = 0 := by
  have hprod : cp1PointClass R *
      ((NovikovSeries.single (N := (cp1GWTensor R).area) (-1 : ℤ) (1 : R)) • cp1PointClass R) =
        1 := by
    rw [Algebra.mul_smul_comm, cp1PointClass_sq_eq_novikovQ, smul_smul,
      NovikovSeries.single_mul_single, neg_add_cancel, mul_one, NovikovSeries.single_zero_one,
      one_smul]
  refine ⟨⟨hprod, isUnit_iff_exists_inv.mpr ⟨_, hprod⟩⟩, fun m ↦ ?_⟩
  rw [cp1PointClass_sq_eq_novikovQ, SmallQuantumCohomology.smul_toCoord,
    SmallQuantumCohomology.one_toCoord, cp1GWTensor_unitIdx, Pi.smul_apply, smul_eq_mul]
  fin_cases m <;> simp

/-- Explicit unit in `(SmallQuantumCohomology (cp1GWTensor R))ˣ` given by `cp1PointClass R`. -/
def cp1PointUnit (R : Type*) [CommRing R] : (SmallQuantumCohomology (cp1GWTensor R))ˣ where
  val := cp1PointClass R
  inv := (NovikovSeries.single (N := (cp1GWTensor R).area) (-1 : ℤ) (1 : R)) • cp1PointClass R
  val_inv := (isUnit_cp1PointClass_and_classical_sq_zero R).1.1
  inv_val := by
    rw [mul_comm]
    exact (isUnit_cp1PointClass_and_classical_sq_zero R).1.1

end CP1QuantumCohomology

/-! ### 4. Hamiltonian Sphere Clutching and the Seidel Representation -/

section SeidelRepresentation

/-- **Hamiltonian $S^2$-fibration clutching structure** for a group $G$ (modeling
$\pi_1(\mathrm{Ham}(M, \omega))$), recording the minimal coupling area shift and vertical Chern
slope homomorphisms on $G$ induced by gluing Hamiltonian fibrations over $S^2 \vee S^2 \to S^2$. -/
structure HamiltonianSphereClutching (G : Type*) [Group G] where
  /-- Coupling area shift homomorphism $\pi_1(\mathrm{Ham}) \to \mathbb{R}$ (in multiplicative
  to additive form via `Multiplicative` or direct law). -/
  couplingArea : G → ℝ
  /-- Vertical first Chern defect $\pi_1(\mathrm{Ham}) \to \mathbb{Z}$. -/
  verticalChern : G → ℤ
  /-- Trivial fibration over $S^2$ has zero coupling area shift. -/
  couplingArea_one : couplingArea 1 = 0
  /-- Concatenating Hamiltonian loops adds coupling area shifts under fibration clutching. -/
  couplingArea_mul : ∀ g₁ g₂ : G, couplingArea (g₁ * g₂) = couplingArea g₁ + couplingArea g₂
  /-- Trivial fibration over $S^2$ has zero vertical Chern defect. -/
  verticalChern_one : verticalChern 1 = 0
  /-- Concatenating Hamiltonian loops adds vertical Chern defects under fibration clutching. -/
  verticalChern_mul : ∀ g₁ g₂ : G, verticalChern (g₁ * g₂) = verticalChern g₁ + verticalChern g₂

/-- Inversion negates both `couplingArea` and `verticalChern` in a `HamiltonianSphereClutching`. -/
theorem HamiltonianSphereClutching.map_inv {G : Type*} [Group G]
    (C : HamiltonianSphereClutching G) (g : G) :
    C.couplingArea g⁻¹ = -C.couplingArea g ∧ C.verticalChern g⁻¹ = -C.verticalChern g := by
  have h1 := C.couplingArea_mul g⁻¹ g
  have h2 := C.verticalChern_mul g⁻¹ g
  rw [inv_mul_cancel, C.couplingArea_one] at h1
  rw [inv_mul_cancel, C.verticalChern_one] at h2
  exact ⟨by linarith, by omega⟩

/-- A **Seidel representation** of a group $G$ (such as $\pi_1(\mathrm{Ham}(M, \omega))$) in the
small quantum cohomology of a `SymplecticGWTensor W`, assigning to each loop $g \in G$ its
section-counting quantum class $\mathcal{S}(g) \in \mathrm{QH}^*(W)$ with $\mathcal{S}(1) = 1$ and
$\mathcal{S}(g_1 g_2) = \mathcal{S}(g_1) \star \mathcal{S}(g_2)$. -/
structure SeidelRepresentation (G : Type*) [Group G]
    {R H B : Type*} [CommRing R] [AddCommGroup H] [DecidableEq H] [Fintype B] [DecidableEq B]
    (W : SymplecticGWTensor R H B) where
  /-- Underlying Hamiltonian $S^2$-fibration clutching invariants. -/
  clutching : HamiltonianSphereClutching G
  /-- Section-counting Seidel class $\mathcal{S}(g) \in \mathrm{QH}^*(W)$. -/
  seidelClass : G → SmallQuantumCohomology W
  /-- The constant loop evaluates to the quantum identity $1 \in \mathrm{QH}^*(W)$. -/
  seidelClass_one : seidelClass 1 = 1
  /-- Clutching $S^2$-fibrations multiplies Seidel classes in small quantum cohomology. -/
  seidelClass_mul : ∀ g₁ g₂ : G, seidelClass (g₁ * g₂) = seidelClass g₁ * seidelClass g₂

namespace SeidelRepresentation

variable {G R H B : Type*} [Group G] [CommRing R] [AddCommGroup H] [DecidableEq H]
  [Fintype B] [DecidableEq B] {W : SymplecticGWTensor R H B} (S : SeidelRepresentation G W)

/-- Every Seidel class $\mathcal{S}(g)$ is invertible in `SmallQuantumCohomology W`, with inverse
$\mathcal{S}(g^{-1})$. -/
theorem mul_inv_seidelClass (g : G) :
    S.seidelClass g * S.seidelClass g⁻¹ = 1 ∧ S.seidelClass g⁻¹ * S.seidelClass g = 1 :=
  ⟨by rw [← S.seidelClass_mul, mul_inv_cancel, S.seidelClass_one],
   by rw [← S.seidelClass_mul, inv_mul_cancel, S.seidelClass_one]⟩

/-- **Seidel group homomorphism** $\mathcal{S}^\times \colon G \to \mathrm{QH}^*(W)^\times$ into the
group of units of small quantum cohomology. -/
def seidelUnitsHom : G →* (SmallQuantumCohomology W)ˣ where
  toFun g :=
    { val := S.seidelClass g
      inv := S.seidelClass g⁻¹
      val_inv := (S.mul_inv_seidelClass g).1
      inv_val := (S.mul_inv_seidelClass g).2 }
  map_one' := Units.ext S.seidelClass_one
  map_mul' g₁ g₂ := Units.ext (S.seidelClass_mul g₁ g₂)

@[simp]
theorem val_seidelUnitsHom (g : G) :
    (S.seidelUnitsHom g : SmallQuantumCohomology W) = S.seidelClass g := by rfl

/-- **Seidel action on Hamiltonian Floer homology** via a `PSSComparison`: each loop $g \in G$
induces an $R$-linear automorphism of `C.floerHomology` by conjugating quantum multiplication by
$\mathcal{S}(g)$ across `Ψ.pssLinearEquiv`. -/
def floerAutomorphism {H' ι : Type*} [AddCommGroup H'] [Finite ι]
    {P : ι → Type*} [∀ i, AddTorsor H' (P i)] {N : H' →+ ℝ}
    {C : FloerChainComplex R H' ι P N}
    (Ψ : PSSComparison (SmallQuantumCohomology W) C) (g : G) :
    C.floerHomology ≃ₗ[R] C.floerHomology :=
  let mulEquiv : SmallQuantumCohomology W ≃ₗ[R] SmallQuantumCohomology W :=
    LinearEquiv.ofLinearMap
      (LinearMap.mulLeft R (S.seidelClass g))
      (LinearMap.mulLeft R (S.seidelClass g⁻¹))
      (LinearMap.ext fun x ↦ by
        simp [LinearMap.mulLeft_apply, ← mul_assoc, (S.mul_inv_seidelClass g).1])
      (LinearMap.ext fun x ↦ by
        simp [LinearMap.mulLeft_apply, ← mul_assoc, (S.mul_inv_seidelClass g).2])
  (Ψ.pssLinearEquiv.symm.trans mulEquiv).trans Ψ.pssLinearEquiv

end SeidelRepresentation

/-- Explicit Seidel representation of `Multiplicative ℤ` on `SmallQuantumCohomology (cp1GWTensor R)`
generated by `cp1PointUnit R`. -/
def cp1SeidelRepresentation (R : Type*) [CommRing R] :
    SeidelRepresentation (Multiplicative ℤ) (cp1GWTensor R) where
  clutching :=
    { couplingArea := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) / 2
      verticalChern := fun g ↦ Multiplicative.toAdd g
      couplingArea_one := by simp
      couplingArea_mul := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, Int.cast_add]; ring
      verticalChern_one := by simp
      verticalChern_mul := fun g₁ g₂ ↦ by simp [toAdd_mul] }
  seidelClass g := ((cp1PointUnit R) ^ (Multiplicative.toAdd g) :
    (SmallQuantumCohomology (cp1GWTensor R))ˣ).val
  seidelClass_one := by simp
  seidelClass_mul g₁ g₂ := by
    rw [toAdd_mul, _root_.zpow_add, Units.val_mul]

/-- Over any nontrivial commutative ring $R$, `cp1SeidelRepresentation R` sends the generator
`Multiplicative.ofAdd 1` to `cp1PointClass R ≠ 1`. -/
theorem cp1SeidelRepresentation_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    (cp1SeidelRepresentation R).seidelClass (Multiplicative.ofAdd 1) = cp1PointClass R ∧
      (cp1SeidelRepresentation R).seidelClass (Multiplicative.ofAdd 1) ≠ 1 := by
  have hval : (cp1SeidelRepresentation R).seidelClass (Multiplicative.ofAdd 1) =
      cp1PointClass R := by simp [cp1SeidelRepresentation, cp1PointUnit]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hcoord := congrArg (fun x ↦ (x.toCoord 1).coeff 0) heq
  simp only [cp1PointClass, SmallQuantumCohomology.basisClass, SmallQuantumCohomology.one_toCoord,
    cp1GWTensor_unitIdx, Pi.single_eq_same] at hcoord
  rw [Pi.single_eq_of_ne (by decide)] at hcoord
  simp at hcoord

end SeidelRepresentation

end PaperLib.Symplectic
