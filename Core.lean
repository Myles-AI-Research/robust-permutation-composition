import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite deterministic parts of endpoint recovery. Costs are not normalized. -/
open Finset
namespace Endpoint
noncomputable section
variable {Q I W E : Type} [Fintype Q] [Fintype I] [Fintype W] [Fintype E]
local notation "P" => Equiv.Perm Q
open scoped Classical

def miss {α : Type} (a b : α) : ℝ := if a = b then 0 else 1
lemma nz {α : Type} (a b : α) : 0 ≤ miss a b := by unfold miss; split <;> norm_num
lemma tri {α : Type} (a b c : α) : miss a c ≤ miss a b + miss b c := by
  by_cases h : a = b
  · subst b; simp [miss]
  · by_cases g : b = c
    · subst b; simp [miss]
    · simp [miss,h,g]; split <;> norm_num

def ham (f g : Q → Q) := ∑ x, miss (f x) (g x)
lemma step (f g : Q → Q) (p : P) (u : Q → Q) :
    ham (f ∘ p) (g ∘ u) ≤ ham f g + ham p u := by
  have a := Equiv.sum_comp p (fun x => miss (f x) (g x))
  unfold ham
  rw [← a, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change miss (f (p x)) (g (u x)) ≤ miss (f (p x)) (g (p x)) + miss (p x) (u x)
  by_cases e : p x = u x
  · simp [e,miss]
  · simp [miss,e]; split_ifs <;> norm_num

def run (f : W → Q → Q) : List W → Q → Q
  | [] => id
  | w :: ws => run f ws ∘ f w

-- The lists are the cartesian power of the actual test alphabet.
def total (p : W → P) (f : W → Q → Q) : ℕ → List W → ℝ
  | 0, ws => ham (run (fun w => p w) ws) (run f ws)
  | n+1, ws => ∑ w, total p f n (w :: ws)

theorem roll (p : W → P) (f : W → Q → Q) (b : ℝ)
    (h : ∑ w, ham (p w) (f w) ≤ Fintype.card W * b) (n : ℕ) (ws : List W) :
    total p f n ws ≤ (Fintype.card W : ℝ)^n *
      (ham (run (fun w => p w) ws) (run f ws) + n*b) := by
  induction n generalizing ws with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    refine le_trans (sum_le_sum fun w _ => ih (w::ws)) ?_
    simp only [run]
    let a := ham (run (fun w => p w) ws) (run f ws)
    have k : 0 ≤ (Fintype.card W : ℝ)^n := by positivity
    refine le_trans (sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
      (add_le_add_left (step (run (fun w => p w) ws) (run f ws) (p w) (f w)) _) k)) ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_succ, pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right h _) _) k)
    exact le_of_eq (by ring)
theorem iid (p : W → P) (f : W → Q → Q) (b : ℝ)
    (h : ∑ w, ham (p w) (f w) ≤ Fintype.card W * b) (n : ℕ) :
    total p f n [] ≤ (Fintype.card W : ℝ)^n * (n*b) := by
  simpa [ham,run,miss] using roll p f b h n []

def triple (A B C : I → P) (i j k : I) : P := ((A i).trans (B j)).trans (C k)
def err (a b : I → P) := ∑ i, ham (a i) (b i)
def balance (w : W → I) : Prop :=
  ∀ g : I → ℝ, (Fintype.card I : ℝ) * ∑ x, g (w x) = Fintype.card W * ∑ i, g i

theorem longRisk [Nonempty I] (A B C a b c : I → P)
    (i j k : W → I) (hi : balance i) (hj : balance j) (hk : balance k)
    (n : ℕ) :
    total (fun w => triple A B C (i w) (j w) (k w))
      (fun w => triple a b c (i w) (j w) (k w)) n [] ≤
      (Fintype.card W : ℝ)^n * (n*((err C c + err B b + err A a) / Fintype.card I)) := by
  apply iid
  have hp : (0 : ℝ) < Fintype.card I := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun w => ham (C (k w)) (c (k w)) + (ham (B (j w)) (b (j w)) + ham (A (i w)) (a (i w)))) fun w _ => ?_) hp.le) ?_
  · exact le_trans (step (C (k w)) (c (k w)) ((A (i w)).trans (B (j w)))
        ((a (i w)).trans (b (j w))))
        (add_le_add_right (step (B (j w)) (b (j w)) (A (i w)) (a (i w))) _)
  · simp only [sum_add_distrib, mul_add]
    unfold err
    rw [hk (fun x => ham (C x) (c x)), hj (fun x => ham (B x) (b x)),
        hi (fun x => ham (A x) (a x))]
    exact le_of_eq (by ring)

variable {K : Type} [Fintype K]
def sq (x y : K → ℝ) := ∑ a, (x a - y a)^2
lemma sq_nn (x y : K → ℝ) : 0 ≤ sq x y := sum_nonneg fun _ _ => sq_nonneg _
lemma sq_tri (x y z : K → ℝ) : sq x y ≤ 2 * (sq x z + sq y z) := by
  unfold sq
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i - 2*z i)]

-- V is reindexed by the true hidden states. A candidate is a permutation of
-- the anchor's rows at each action, identity being the unknown true match.
def cost (V : I → Q → K → ℝ) (r : I) (p : I → P) :=
  ∑ i, ∑ x, sq (V r x) (V i (p i x))

theorem anchorRound (V : I → Q → K → ℝ)
    (sep : ∀ i x y, x ≠ y → 2 ≤ sq (V i x) (V i y))
    (r : I) (p : I → P) :
    err (fun _ => Equiv.refl Q) p ≤
      cost V r (fun _ => Equiv.refl Q) + cost V r p := by
    unfold err ham cost
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    change miss x (p i x) ≤ sq (V r x) (V i x) + sq (V r x) (V i (p i x))
    by_cases e : x = p i x
    · unfold miss; rw [ite_eq_left e]; exact add_nonneg (sq_nn _ _) (sq_nn _ _)
    · simp only [miss, ite_eq_right e]
      have h₀ := sep i x _ e
      have h₁ := sq_tri (V i x) (V i (p i x)) (V r x)
      have comm (x y : K → ℝ) : sq x y = sq y x :=
        sum_congr rfl fun a _ => by ring
      rw [comm (V i x) (V r x),comm (V i (p i x)) (V r x)] at h₁
      linarith

def shifted (p : I → P) (t : I) (i : I) := (p t).symm.trans (p i)
def truthCost (V : I → Q → K → ℝ) (t : I) := cost V t (fun _ => Equiv.refl Q)
def deviation (V : I → Q → K → ℝ) (p : I → P) (t : I) :=
  cost V t (shifted p t)

lemma sq_comm (x y : K → ℝ) : sq x y = sq y x := sum_congr rfl fun a _ => by ring

lemma deviationBound (V : I → Q → K → ℝ) (p : I → P) (r : I) :
    ∑ t, deviation V p t ≤ 4 * (Fintype.card I : ℝ) * cost V r p := by
  let d := fun i => ∑ x, sq (V r x) (V i (p i x))
  have line (t i : I) :
      ∑ x, sq (V t x) (V i (shifted p t i x)) ≤ 2 * (d t + d i) := by
    rw [← Equiv.sum_comp (p t) (fun x => sq (V t x) (V i (shifted p t i x)))]
    unfold d
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [shifted,Equiv.trans_apply,Equiv.symm_apply_apply]
    have h := sq_tri (V t (p t x)) (V i (p i x)) (V r x)
    rwa [sq_comm _ (V r x),sq_comm (V i (p i x)) (V r x)] at h
  unfold deviation cost
  refine le_trans (sum_le_sum (fun t _ => sum_le_sum (fun i _ => line t i))) ?_
  change _ ≤ 4 * (Fintype.card I : ℝ) * ∑ i, d i
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem align [Nonempty I] (V : I → Q → K → ℝ)
    (sep : ∀ i x y, x ≠ y → 2 ≤ sq (V i x) (V i y))
    (r : I) (p : I → P) (best : ∀ t, cost V r p ≤ truthCost V t) :
    ∃ t, (Fintype.card I : ℝ) * err (fun _ => Equiv.refl Q) (shifted p t) ≤
      5 * ∑ t, truthCost V t := by
  obtain ⟨t,_,ht⟩ := exists_min_image (univ : Finset I)
      (fun i => err (fun _ => Equiv.refl Q) (shifted p i)) univ_nonempty
  refine ⟨t,?_⟩
  have line := sum_le_sum (s := univ) (fun i hi =>
    le_trans (ht i hi) (anchorRound V sep i (shifted p i)))
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib] at line
  have b := sum_le_sum (s := univ) (fun i _ => best i)
  rw [sum_const, card_univ, nsmul_eq_mul] at b
  have h := deviationBound V p r
  unfold deviation at h
  unfold truthCost at *
  linarith

-- The scalar graph gap is the only expansion input. The edge set may
-- contain parallel copies. The normalization here uses the outgoing degree.
def gap (s t : E → I) (g : ℝ) : Prop :=
  ∀ f : I → ℝ, g * (∑ i, ∑ j, (f i - f j)^2) ≤
      Fintype.card I * ∑ e, (f (s e) - f (t e))^2
def energy (s t : E → I) (V : I → Q → K → ℝ) :=
  ∑ e, ∑ x, sq (V (s e) x) (V (t e) x)

theorem vectorGap (s t : E → I) (g : ℝ) (hg : gap s t g)
    (V : I → Q → K → ℝ) :
    g * ∑ i, truthCost V i ≤ Fintype.card I * energy s t V := by
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun a _ =>
    hg (fun i => V i x a)
  simp only [← mul_sum] at h
  unfold truthCost cost energy sq
  simp only [Equiv.refl_apply]
  have swap (f : Q → K → I → I → ℝ) :
      ∑ i, ∑ j, ∑ x, ∑ a, f x a i j = ∑ x, ∑ a, ∑ i, ∑ j, f x a i j := by
    rw [show (∑ i, ∑ j, ∑ x, ∑ a, f x a i j) =
      ∑ i, ∑ x, ∑ j, ∑ a, f x a i j from sum_congr rfl fun i _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by
      rw [sum_comm (f := fun a i => ∑ j, f x a i j)]
      exact sum_congr rfl fun i _ => sum_comm
  rw [swap (fun x a i j => (V i x a - V j x a)^2)]
  rw [sum_comm (f := fun e x => ∑ a, (V (s e) x a - V (t e) x a)^2)]
  simp_rw [sum_comm (f := fun e a => (V (s e) _ a - V (t e) _ a)^2)]
  exact h
-- H is the target multiplicity. The observed multiset can be arbitrary.
-- L counts missing true votes and D charges low-coverage cells.
omit [Fintype I] in
theorem voteEnergy (s t : E → I) (V : I → Q → K → ℝ)
    (w lost low : E → Q → ℝ) (H B slack : ℝ)
    (cap : ∀ e x, sq (V (s e) x) (V (t e) x) ≤ 4)
    (cover : ∀ e x, H ≤ w e x + lost e x + H*low e x)
    (nn : ∀ e x, 0 ≤ lost e x + H*low e x)
    (loss : ∑ e, ∑ x, lost e x ≤ 2*B)
    (fit : ∑ e, ∑ x, w e x * sq (V (s e) x) (V (t e) x) ≤ 2*B + slack) :
    H * energy s t V ≤ 10*B + slack + 4*H*(∑ e, ∑ x, low e x) := by
  have line (e : E) (x : Q) :
      H * sq (V (s e) x) (V (t e) x) ≤
        w e x * sq (V (s e) x) (V (t e) x) + 4*lost e x + 4*H*low e x := by
    have a := mul_le_mul_of_nonneg_right (cover e x)
      (sq_nn (V (s e) x) (V (t e) x))
    have b := mul_le_mul_of_nonneg_left (cap e x) (nn e x)
    linarith
  have b := sum_le_sum (s := univ) fun e _ => sum_le_sum (s := univ) fun x _ => line e x
  simp only [sum_add_distrib, ← mul_sum] at b
  unfold energy
  linarith

theorem sync [Nonempty I] (s t : E → I) (V : I → Q → K → ℝ)
    (r : I) (p : I → P) (g H U : ℝ) (gp : 0 ≤ g) (hp : 0 ≤ H)
    (hg : gap s t g)
    (sep : ∀ i x y, x ≠ y → 2 ≤ sq (V i x) (V i y))
    (best : ∀ t, cost V r p ≤ truthCost V t)
    (budget : H * energy s t V ≤ U) :
    ∃ j, H*g*err (fun _ => Equiv.refl Q) (shifted p j) ≤ 5*U := by
  obtain ⟨j,hj⟩ := align V sep r p best
  refine ⟨j,?_⟩
  have gc := vectorGap s t g hg V
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
  linarith [mul_le_mul_of_nonneg_left hj (mul_nonneg hp gp),
     mul_le_mul_of_nonneg_left gc hp,
     mul_le_mul_of_nonneg_left budget (show (0:ℝ) ≤ Fintype.card I by positivity)]

-- M is the middle map expressed in the gauges of the fitted first and
-- last stages. Use the true input cell, even if a bad record moved rows.
variable {R : Type} [Fintype R]
def countBad {α : Type} [Fintype α] (f g : α → Q) := ∑ z, miss (f z) (g z)

theorem calibrate (M m : I → P) (j : R → I) (x y a b : R → Q) (h : ℝ)
    (hc : ∀ f : I → Q → ℝ, ∑ z, f (j z) (x z) = h * ∑ i, ∑ u, f i u)
    (label : ∀ z, M (j z) (x z) = y z)
    (best : countBad (fun z => m (j z) (a z)) b ≤
      countBad (fun z => M (j z) (a z)) b) :
    h * err M m ≤ 2 * (countBad x a + countBad y b) := by
  have one (z : R) (u : I → P) :
      miss (M (j z) (x z)) (u (j z) (x z)) ≤
      miss (u (j z) (a z)) (b z) + (miss (x z) (a z) + miss (y z) (b z)) := by
    rw [label z]
    by_cases e : x z = a z
    · by_cases f : y z = b z
      · rw [e,f]; simp [miss, eq_comm]
      · unfold miss; split_ifs <;> norm_num
    · unfold miss; split_ifs <;> norm_num
  have two (z : R) : miss (M (j z) (a z)) (b z) ≤
      miss (x z) (a z) + miss (y z) (b z) := by
    by_cases e : x z = a z
    · rw [← e,label]; simp [miss]
    · unfold miss; split_ifs <;> norm_num
  have u := sum_le_sum (s := univ) fun z _ => one z m
  have v := sum_le_sum (s := univ) fun z _ => two z
  simp only [sum_add_distrib] at u v
  rw [hc (fun i u => miss (M i u) (m i u))] at u
  unfold countBad at *
  unfold err ham
  linarith

-- A coherent attack survives all consistency checks.
omit [Fintype Q] in
theorem coherent {α : Type} [Fintype α] (p q r : α → Q) :
    countBad p q ≤ countBad p r + countBad q r := by
  unfold countBad
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := tri (p i) (r i) (q i)
  simpa [miss,eq_comm] using h

-- Pairwise action coverage cannot certify a missing parity class.
theorem parity (a b c x : Bool) :
    (Bool.xor (Bool.xor (Bool.xor x a) b) c = x ↔
       Bool.xor (Bool.xor a b) c = false) := by decide +revert

-- All four pairs of half masks have equal weight.
theorem four (a b : Bool) :
    ∑ p : Bool × Bool, (if p.1 = a ∧ p.2 = b then (1:ℕ) else 0) = 1 := by
  simp [← Prod.mk.injEq]

-- A single changed input or a spurious duplicate can erase a correct
-- singleton. The auxiliary permutation assigns equal clean outputs to rows.
omit [Fintype Q] in
lemma erasedPoint (truth obs : Q → Q) (x z : Q) (inj : Function.Injective truth)
    (ne : x ≠ z) (dup : obs x = obs z) :
    1 ≤ miss (truth x) (obs x) + miss (truth z) (obs z) := by
  have h := mt (@inj x z) ne
  unfold miss
  split_ifs <;> norm_num
  exact (h (by grind)).elim

omit [Fintype Q] in
lemma falsePoint (A D : Q → Q) (L R : Q → Q) (x y : Q)
    (inj : Function.Injective D) (hit : L x = R y) (A' : Q → Q) :
    miss (A x) (A' y) ≤ miss (D (A x)) (L x) + miss (D (A' y)) (R y) := by
  have eq : miss (A x) (A' y) = miss (D (A x)) (D (A' y)) := by simp [miss,inj.eq_iff]
  rw [eq,hit]
  simpa [miss,eq_comm] using tri (D (A x)) (R y) (D (A' y))

-- Moving between the two equivalent gauge conventions preserves errors.
theorem inverseError (a b : I → P) :
    err (fun i => (a i).symm) (fun i => (b i).symm) = err a b := by
  unfold err ham
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (a i) (fun x => miss ((a i).symm x) ((b i).symm x))]
  refine sum_congr rfl fun x _ => ?_
  simp [miss, Equiv.eq_symm_apply, eq_comm]

omit [Fintype Q] [Fintype I] in
theorem rename (A B C : I → P) (u v : P) (i j k : I) :
    triple (fun l => (A l).trans u)
      (fun l => (u.symm.trans (B l)).trans v) (fun l => v.symm.trans (C l)) i j k =
    triple A B C i j k := by
  ext x
  simp [triple]

-- Unnormalized deterministic interface, G = r*d*lambda.
-- L,R are counts of edited labels and D is the right coverage deficit.
theorem combine {a b c L R D r G lam : ℝ}
    (nn : 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ L ∧ 0 ≤ R)
    (_lp : 0 ≤ lam) (lu : lam ≤ 1)
    (left : G*a ≤ 800*L) (right : G*c ≤ 800*R + 20*r*D)
    (middle : G*b ≤ 4*lam*L + 2*G*a + 4*G*c) :
    G*(c + b + a) ≤ 4000*(L+R)+100*r*D := by
  linarith [mul_le_mul_of_nonneg_right lu nn.2.2.1, nn.2.2.1]

theorem adaptive {a b c L R G lam : ℝ}
    (nL : 0 ≤ L) (nR : 0 ≤ R) (_gp : 0 ≤ G)
    (lp : 0 < lam) (lu : lam ≤ 1)
    (left : G*a ≤ 200*L) (right : lam*G*c ≤ 100*lam*R + 40*G*a)
    (middle : G*b ≤ 4*lam*L + 2*G*a + 4*G*c) :
    lam*G*(c + b + a) ≤ 40604*(L+R) := by
  have h := mul_le_mul_of_nonneg_left middle lp.le
  have f := mul_le_mul_of_nonneg_left left lp.le
  linarith [mul_le_mul_of_nonneg_right lu nL, mul_le_mul_of_nonneg_right lu nR,
    mul_le_mul_of_nonneg_right (show lam*lam ≤ 1 by nlinarith) nL]

theorem conditionalMain [Nonempty I] (A B C a b c : I → P)
    (i j k : W → I) (hi : balance i) (hj : balance j) (hk : balance k)
    (n : ℕ) (L R D r G lam : ℝ)
    (nn : 0 ≤ L ∧ 0 ≤ R) (gp : 0 < G) (lp : 0 ≤ lam) (lu : lam ≤ 1)
    (left : G*err A a ≤ 800*L) (right : G*err C c ≤ 800*R + 20*r*D)
    (middle : G*err B b ≤ 4*lam*L + 2*G*err A a + 4*G*err C c) :
    total (fun w => triple A B C (i w) (j w) (k w))
      (fun w => triple a b c (i w) (j w) (k w)) n [] ≤
      (Fintype.card W : ℝ)^n * (n*(((4000*(L+R)+100*r*D)/G) / Fintype.card I)) := by
  have h : ∀ u v : I → P, 0 ≤ err u v :=
    fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nz _ _
  have k₁ := combine ⟨h _ _, h _ _, nn⟩ lp lu left right middle
  apply le_trans (longRisk A B C a b c i j k hi hj hk n)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
  rw [le_div_iff₀ gp,mul_comm]
  exact k₁

-- If two possible hidden inputs of C are never used, swapping their
-- images produces the identical transcript and different held-out answers.
omit [Fintype Q] [Fintype R] in
theorem unseen (p : P) (x y : Q) (ne : x ≠ y) (z : R → Q)
    (avoid : ∀ i, z i ≠ x ∧ z i ≠ y) :
    ∃ u : P, (∀ i, u (z i) = p (z i)) ∧ u x ≠ p x ∧ u y ≠ p y := by
  refine ⟨(Equiv.swap x y).trans p, ?_, ?_, ?_⟩
  · intro i
    simp [Equiv.swap_apply_of_ne_of_ne (avoid i).1 (avoid i).2]
  · simp [ne.symm]
  · simp [ne]

-- A feasible candidate is described in hidden coordinates for analysis.
-- Its fit is compared only with the cost of the one-hot true assignment.
structure Side (I Q E K : Type) [Fintype I] [Fintype Q] [Fintype E] [Fintype K]
    (r g B D : ℝ) where
  s : E → I
  t : E → I
  V : I → Q → K → ℝ
  p : I → Equiv.Perm Q
  a : I
  w : E → Q → ℝ
  lost : E → Q → ℝ
  low : E → Q → ℝ
  expansion : gap s t g
  sep : ∀ i x y, x ≠ y → 2 ≤ sq (V i x) (V i y)
  cap : ∀ e x, sq (V (s e) x) (V (t e) x) ≤ 4
  best : ∀ u, cost V a p ≤ truthCost V u
  cover : ∀ e x, r/16 ≤ w e x + lost e x + r/16 * low e x
  nonneg : ∀ e x, 0 ≤ lost e x + r/16 * low e x
  loss : ∑ e, ∑ x, lost e x ≤ 2*B
  deficit : ∑ e, ∑ x, low e x = D
  fit : ∑ e, ∑ x, w e x * sq (V (s e) x) (V (t e) x) ≤ 2*B

theorem Side.bound [Nonempty I] {r g B D : ℝ} (S : Side I Q E K r g B D)
    (hr : 0 < r) (hg : 0 < g) :
    ∃ u, r*g * err (fun _ => Equiv.refl Q) (shifted S.p u) ≤
      800*B + 20*r*D := by
  have h := voteEnergy S.s S.t S.V S.w S.lost S.low (r/16) B 0
    S.cap S.cover S.nonneg S.loss (by simpa using S.fit)
  rw [S.deficit] at h
  obtain ⟨u,hu⟩ := sync S.s S.t S.V S.a S.p g _ _ hg.le (by positivity)
    S.expansion S.sep S.best h
  exact ⟨u,by linarith⟩

-- Reinsert arbitrary physical labels before comparing an estimated family
-- with the truth after a single global relabeling.
def alignTo (C p : I → P) (u : I) (i : I) := (p u).trans (C i)
def aligned (C p : I → P) (i : I) := (p i).trans (C i)
lemma aligned_err (C p : I → P) (u : I) :
    err (alignTo C p u) (aligned C p) =
      err (fun _ => Equiv.refl Q) (shifted p u) := by
  unfold err ham
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (p u) (fun x => miss ((Equiv.refl Q) x) (shifted p u i x))]
  simp [alignTo,aligned,shifted,miss]

-- The actual calibration multiplicities are supplied through hc, hdist.
-- ABar and CBar are mappings from hidden coordinates to physical states.
theorem deterministic [Nonempty I] {r g lam L N D : ℝ}
    (S : Side I Q E K r g L 0) (T : Side I Q E K r g N D)
    (hr : 0 < r) (hg : 0 < g) (hl : 0 < lam) (hu : lam ≤ 1)
    (hn : 0 ≤ L ∧ 0 ≤ N)
    (ABar B CBar b : I → P)
    (w₁ w₂ w₃ : W → I) (h₁ : balance w₁) (h₂ : balance w₂) (h₃ : balance w₃)
    (j : R → I) (a z : R → Q) (h : ℝ) (mass : 2*lam*h = r*g)
    (minimum : ∀ M : I → P, countBad (fun l => b (j l) (a l)) z ≤
       countBad (fun l => M (j l) (a l)) z)
    (samples : ∀ u v : I, ∃ x y : R → Q,
       (∀ f : I → Q → ℝ, ∑ l, f (j l) (x l) = h * ∑ i, ∑ t, f i t) ∧
       (∀ l, ((S.p u).trans ((B (j l)).trans (T.p v).symm)) (x l) = y l) ∧
       countBad x a + countBad y z ≤ L +
          h * err (alignTo ABar S.p u) (aligned ABar S.p) +
          2*h * err (alignTo CBar T.p v) (aligned CBar T.p))
    (n : ℕ) :
    total (fun w => triple (fun i => (ABar i).symm) B CBar (w₁ w) (w₂ w) (w₃ w))
      (fun w => triple (fun i => (aligned ABar S.p i).symm) b (aligned CBar T.p)
        (w₁ w) (w₂ w) (w₃ w)) n [] ≤
    (Fintype.card W : ℝ)^n * (n*(((4000*(L+N)+100*r*D)/(r*g)) / Fintype.card I)) := by
  obtain ⟨u,us⟩ := S.bound hr hg
  obtain ⟨v,vt⟩ := T.bound hr hg
  obtain ⟨x,y,hc,hy,hd⟩ := samples u v
  let M := fun i => (S.p u).trans ((B i).trans (T.p v).symm)
  let A := fun i => (alignTo ABar S.p u i).symm
  let C := alignTo CBar T.p v
  have he (w : W) : triple (fun i => (ABar i).symm) B CBar (w₁ w) (w₂ w) (w₃ w) =
      triple A M C (w₁ w) (w₂ w) (w₃ w) := by
    ext x
    simp [A,C,M,triple,alignTo]
  rw [funext he]
  apply conditionalMain A M C _ b _ w₁ w₂ w₃ h₁ h₂ h₃ n L N D r (r*g) lam hn
    (by positivity) hl.le hu
  · unfold A
    rw [inverseError, aligned_err]
    simpa using us
  · unfold C
    rw [aligned_err]
    exact vt
  · have cal := calibrate M b j x y a z h hc hy (minimum M)
    unfold A C
    rw [inverseError, ← mass]
    have hh := mul_le_mul_of_nonneg_left cal hl.le
    have ht := mul_le_mul_of_nonneg_left hd hl.le
    linarith

#print axioms Side.bound
#print axioms aligned_err
#print axioms deterministic

-- Section 10. Average the binary inequalities by flipping one color.
def flipAt (a : Q) : (Q → Bool) ≃ (Q → Bool) where
  toFun f := fun x => if x = a then !(f x) else f x
  invFun f := fun x => if x = a then !(f x) else f x
  left_inv f := by funext x; by_cases h : x = a <;> simp [h]
  right_inv f := by funext x; by_cases h : x = a <;> simp [h]

lemma cutMean (x y : Q) :
    2 * ∑ f : Q → Bool, miss (f x) (f y) =
       (Fintype.card (Q → Bool) : ℝ) * miss x y := by
  by_cases e : x = y
  · simp [e,miss]
  have h (f : Q → Bool) :
      miss (f x) (f y) + miss (flipAt x f x) (flipAt x f y) = 1 := by
    simp [flipAt,ne_comm.mp e,miss]
    cases f x <;> cases f y <;> norm_num
  have s := sum_congr (s₁ := univ) rfl (fun f _ => h f)
  rw [sum_add_distrib,Equiv.sum_comp (flipAt x) (fun f => miss (f x) (f y))] at s
  simp [miss,e] at s ⊢
  linarith

def pairSum {Y : Type} (f : I → Y) := ∑ i, ∑ j, miss (f i) (f j)
def edges {Y : Type} (s t : E → I) (f : I → Y) := ∑ e, miss (f (s e)) (f (t e))
theorem multiCut (s t : E → I) (u : I → Q) (a b : ℝ)
    (cut : ∀ v : I → Bool, pairSum v ≤ a * edges s t v + b) :
    pairSum u ≤ a * edges s t u + 2*b := by
  have n : (0:ℝ) < Fintype.card (Q → Bool) := by positivity
  have h := sum_le_sum (s := univ) fun (f : Q → Bool) _ => show
      2 * pairSum (f ∘ u) ≤ 2*(a*edges s t (f ∘ u)+b) from
      mul_le_mul_of_nonneg_left (cut _) (by norm_num)
  have lhs (i : I) : (∑ f : Q → Bool, ∑ j, 2*miss (f (u i)) (f (u j))) =
      (Fintype.card (Q → Bool) : ℝ) * ∑ j, miss (u i) (u j) := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_sum,cutMean]
  have A : (∑ f : Q → Bool, 2 * pairSum (f ∘ u)) =
      (Fintype.card (Q → Bool) : ℝ) * pairSum u := by
    unfold pairSum
    simp only [Function.comp_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [lhs, mul_sum]
  have B : (∑ f : Q → Bool, 2 * edges s t (f ∘ u)) =
      (Fintype.card (Q → Bool) : ℝ) * edges s t u := by
    unfold edges
    simp only [Function.comp_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum,cutMean]
  rw [A,← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  rw [← mul_sum] at B
  apply le_of_mul_le_mul_left _ n
  linarith [congrArg (a * ·) B]

-- The final conversion from two panel cuts to the certificate.
theorem certifiedRate {a b c f g A k B F βl βr : ℝ}
    (hp : 0 < k) (hn : 0 ≤ A) (res : f+g ≤ B+F)
    (left : 2*k*a ≤ (A*k-2)*f+2*k*βl)
    (right : 3*c ≤ A*g+3*βr)
    (mid : k*b ≤ 2*f+k*a+2*k*c) :
    a+b+c ≤ A*(B+F)+2*βl+3*βr := by
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left right hp.le,
    mul_le_mul_of_nonneg_left res (mul_nonneg hn hp.le)]
#print axioms cutMean
#print axioms multiCut
#print axioms certifiedRate

-- Quota bounds on the actual index pairs suffice for the calibration
-- assumption of deterministic. No per-action error hypothesis is needed.
theorem exposure (u v : R → I) (l r z : R → Q) (A a C c : I → P) (h L : ℝ)
    (first : ∀ f : I → Q → ℝ, (∀ i x, 0 ≤ f i x) →
       ∑ t, f (u t) (l t) ≤ h * ∑ i, ∑ x, f i x)
    (last : ∀ f : I → Q → ℝ, (∀ i x, 0 ≤ f i x) →
       ∑ t, f (v t) (r t) ≤ 2*h * ∑ i, ∑ x, f i x)
    (edits : countBad r z ≤ L) :
    countBad (fun t => A (u t) (l t)) (fun t => a (u t) (l t)) +
    countBad (fun t => (C (v t)).symm (r t)) (fun t => (c (v t)).symm (z t))
      ≤ L + h * err A a + 2*h * err C c := by
  have m := first (fun i x => miss (A i x) (a i x)) (fun _ _ => nz _ _)
  have k := last (fun i x => miss ((C i).symm x) ((c i).symm x)) (fun _ _ => nz _ _)
  have j := sum_le_sum (s := univ) fun t _ => tri ((C (v t)).symm (r t))
     ((c (v t)).symm (r t)) ((c (v t)).symm (z t))
  rw [sum_add_distrib] at j
  have b : (∑ t, miss ((c (v t)).symm (r t)) ((c (v t)).symm (z t))) =
      countBad r z := by simp [countBad,miss]
  rw [b] at j
  rw [← inverseError C c]
  unfold countBad err ham at *
  linarith

-- Full balance for a role follows from equal fiber sums in the training set.
theorem complement [Nonempty I] {U : Type} [Fintype U]
    (w : W → I) (u : U → I) (d : ℝ)
    (both : ∀ f : I → ℝ, ∑ x, f (w x) + ∑ x, f (u x) = d * ∑ i, f i)
    (train : balance u) : balance w := by
  have c := both (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at c
  intro f
  have h := congrArg (fun z => (Fintype.card I : ℝ) * z) (both f)
  linarith [train f,congrArg (fun z => z * ∑ i, f i) c]

-- Role reassignment can distinguish two observationally equal models.
theorem wrongOrder :
    ∃ (U B : Equiv.Perm (Fin 3)),
      (∀ x, (U.trans (U.symm.trans B)) x = B x) ∧
      ∃ x, ((U.symm.trans B).trans U) x ≠ B x := by
  use Equiv.swap 0 1, Equiv.swap 1 2
  constructor
  · intro x; simp
  · exact ⟨0,by decide⟩

#print axioms exposure
#print axioms complement
#print axioms wrongOrder

#print axioms erasedPoint
#print axioms falsePoint
#print axioms inverseError
#print axioms rename
#print axioms combine
#print axioms adaptive
#print axioms conditionalMain
#print axioms unseen

#print axioms longRisk
#print axioms align
#print axioms vectorGap
#print axioms voteEnergy
#print axioms sync
#print axioms calibrate
#print axioms coherent
#print axioms parity
#print axioms four
end
end Endpoint




