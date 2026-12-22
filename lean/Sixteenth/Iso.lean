import Sixteenth.Cube

/-! The edge-isoperimetric profile, through the recursion for the number of edges in an initial segment. -/

open Finset

namespace Sixteenth

/-- Number of edges in the subcube graph on `{0, …, n - 1}` in binary. -/
def ed : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => ed ((n + 2) / 2) + ed ((n + 3) / 2) + (n + 2) / 2
decreasing_by all_goals omega

lemma ed_even (n : ℕ) : ed (2 * n) = 2 * ed n + n := by
  rcases n with _ | n
  · simp [ed]
  · rw [show 2 * (n + 1) = 2 * n + 2 by ring, ed, show (2 * n + 2) / 2 = n + 1 by omega,
      show (2 * n + 3) / 2 = n + 1 by omega]; ring

lemma ed_odd (n : ℕ) : ed (2 * n + 1) = ed n + ed (n + 1) + n := by
  rcases n with _ | n
  · simp [ed]
  · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, ed,
      show (2 * n + 1 + 2) / 2 = n + 1 by omega, show (2 * n + 1 + 3) / 2 = n + 1 + 1 by omega]

/-- Superadditivity with gain, the only combinatorial input to edge isoperimetry. -/
lemma ed_add (a b : ℕ) : ed a + ed b + min a b ≤ ed (a + b) := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst h
    by_cases ha0 : a = 0
    · subst ha0; simp [ed]
    by_cases hb0 : b = 0
    · subst hb0; simp [ed]
    by_cases h2 : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h2; simp [ed]
    obtain ⟨u, hu⟩ := Nat.even_or_odd' a
    obtain ⟨v, hv⟩ := Nat.even_or_odd' b
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · have := ih _ (by omega) u v rfl
      rw [← mul_add, ed_even, ed_even, ed_even]; omega
    · have h1 := ih _ (by omega) u v rfl
      have h2 := ih _ (by omega) u (v + 1) rfl
      rw [← add_assoc, ← mul_add, ed_even, ed_odd, ed_odd]
      rw [← add_assoc] at h2; omega
    · have h1 := ih _ (by omega) u v rfl
      have h2 := ih _ (by omega) (u + 1) v rfl
      rw [show 2 * u + 1 + 2 * v = 2 * (u + v) + 1 by ring, ed_even, ed_odd, ed_odd]
      rw [show u + 1 + v = u + v + 1 by ring] at h2; omega
    · have h1 := ih _ (by omega) (u + 1) v rfl
      have h2 := ih _ (by omega) u (v + 1) rfl
      rw [show 2 * u + 1 + (2 * v + 1) = 2 * (u + v + 1) by ring, ed_even, ed_odd, ed_odd]
      rw [show u + 1 + v = u + v + 1 by ring] at h1
      rw [← add_assoc] at h2; omega

/-- Edge boundary of an initial segment of length `a` in dimension `n`. -/
def prof (n a : ℕ) : ℤ := n * a - 2 * ed a

lemma prof_succ (n a : ℕ) : prof (n + 1) a = a + prof n a := by
  unfold prof; push_cast; ring

lemma prof_even (n a : ℕ) : prof (n + 1) (2 * a) = 2 * prof n a := by
  unfold prof; rw [ed_even]; push_cast; ring

lemma prof_odd (n a : ℕ) : prof (n + 1) (2 * a + 1) = prof n a + prof n (a + 1) + 1 := by
  unfold prof; rw [ed_odd]; push_cast; ring

lemma prof_symm (n a b : ℕ) (h : a + b = 2 ^ n) : prof n a = prof n b := by
  induction n generalizing a b with
  | zero =>
    have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by simp at h; omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [prof, ed]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨u, hu⟩ := Nat.even_or_odd' a
    obtain ⟨v, hv⟩ := Nat.even_or_odd' b
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [prof_even, prof_even, ih u v (by omega)]
    · omega
    · omega
    · rw [prof_odd, prof_odd, ih u (v + 1) (by omega), ih (u + 1) v (by omega)]; ring

lemma prof_nonneg (n a : ℕ) (h : a ≤ 2 ^ n) : 0 ≤ prof n a := by
  induction n generalizing a with
  | zero =>
    have : a = 0 ∨ a = 1 := by simp at h; omega
    rcases this with rfl | rfl <;> simp [prof, ed]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' a
    · rw [prof_even]; have := ih u (by omega); omega
    · rw [prof_odd]; have := ih u (by omega); have := ih (u + 1) (by omega); omega

lemma prof_one_two (n : ℕ) :
    (∀ a : ℕ, 3 * a ≤ 2 * 2 ^ n → (a : ℤ) ≤ prof n a) ∧ ∀ a : ℕ, 3 * a ≤ 2 ^ n → 2 * (a : ℤ) ≤ prof n a := by
  induction n with
  | zero =>
    constructor <;> intro a h <;> (have : a = 0 := by simp at h; omega) <;> subst this <;>
      simp [prof, ed]
  | succ n ih =>
    constructor <;> intro a h <;> rw [pow_succ] at h
    · by_cases ha : a ≤ 2 ^ n
      · rw [prof_succ]; have := prof_nonneg n a ha; omega
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 ha).le
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show c ≤ 2 ^ n by omega)
        rw [prof_symm (n + 1) (2 ^ n + c) d (by rw [pow_succ]; omega), prof_succ,
          prof_symm n d c (by omega)]
        have := ih.2 c (by omega)
        omega
    · rw [prof_succ]; have := ih.1 a (by omega); omega

lemma prof_two {n a : ℕ} (h : 3 * a ≤ 2 ^ n) : 2 * (a : ℤ) ≤ prof n a := (prof_one_two n).2 a h

lemma prof_three {n a : ℕ} (h : 6 * a ≤ 2 ^ n) : 3 * (a : ℤ) ≤ prof n a := by
  rcases n with _ | n
  · have : a = 0 := by simp at h; omega
    subst this; simp [prof, ed]
  · rw [pow_succ] at h; rw [prof_succ]; have := prof_two (n := n) (a := a) (by omega); omega

lemma prof_four {n a : ℕ} (h : 12 * a ≤ 2 ^ n) : 4 * (a : ℤ) ≤ prof n a := by
  rcases n with _ | n
  · have : a = 0 := by simp at h; omega
    subst this; simp [prof, ed]
  · rw [pow_succ] at h; rw [prof_succ]; have := prof_three (n := n) (a := a) (by omega); omega

lemma prof_co {n a : ℕ} (h : 2 ^ n ≤ 3 * a) (h' : a ≤ 2 ^ n) : (2 ^ n : ℤ) - a ≤ prof n a := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h'
  rw [prof_symm n a b hb.symm]
  have := (prof_one_two n).1 b (by omega)
  have : (2 ^ n : ℤ) = a + b := by exact_mod_cast hb
  omega

lemma prof_half {n a : ℕ} (h : 2 ^ n ≤ 6 * a) (h' : 3 * a ≤ 2 ^ n) :
    (2 ^ n : ℤ) ≤ 2 * prof n a := by
  rcases n with _ | n
  · simp at h h'; omega
  · rw [pow_succ] at h h'
    rw [prof_succ, pow_succ]; have := prof_co (n := n) (a := a) (by omega) (by omega); omega

lemma prof_five {n a : ℕ} (h : 24 * a ≤ 2 ^ n) : 5 * (a : ℤ) ≤ prof n a := by
  rcases n with _ | n
  · have : a = 0 := by simp at h; omega
    subst this; simp [prof, ed]
  · rw [pow_succ] at h; rw [prof_succ]; have := prof_four (n := n) (a := a) (by omega); omega

lemma prof_quarter {n a : ℕ} (h : 2 ^ n ≤ 12 * a) (h' : 6 * a ≤ 2 ^ n) :
    (2 ^ n : ℤ) + 4 * a ≤ 4 * prof n a := by
  rcases n with _ | n
  · simp at h h'; omega
  · rw [pow_succ] at h h'
    rw [prof_succ, pow_succ]; have := prof_half (n := n) (a := a) (by omega) (by omega); omega

lemma prof_eighth {n a : ℕ} (h : 2 ^ n ≤ 24 * a) (h' : 12 * a ≤ 2 ^ n) :
    (2 ^ n : ℤ) + 16 * a ≤ 8 * prof n a := by
  rcases n with _ | n
  · simp at h h'; omega
  · rw [pow_succ] at h h'
    rw [prof_succ, pow_succ]; have := prof_quarter (n := n) (a := a) (by omega) (by omega); omega

/-- `Q(x) ≥ (k + 2) x` for `x ≤ 1 / (3 * 2^k)`. -/
lemma prof_low (k : ℕ) : ∀ {n a : ℕ}, 3 * 2 ^ k * a ≤ 2 ^ n → ((k : ℤ) + 2) * a ≤ prof n a := by
  induction k with
  | zero => intro n a h; have := prof_two (n := n) (a := a) (by simpa using h); push_cast; linarith
  | succ k ih =>
    intro n a h
    rcases n with _ | n
    · have : a = 0 := by
        by_contra h0
        have h1 : 1 ≤ 2 ^ (k + 1) * a := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero h0)
        rw [mul_assoc] at h; omega
      subst this; simp [prof, ed]
    · have := ih (n := n) (a := a) (by rw [pow_succ, pow_succ] at h; nlinarith)
      rw [prof_succ]; push_cast; linarith

/-- `Q(x) ≥ k x + 1 / 2^(k+1)` for `1 / (6 * 2^k) ≤ x ≤ 1 / (3 * 2^k)`. -/
lemma prof_corner (k : ℕ) : ∀ {n a : ℕ}, 2 ^ n ≤ 6 * 2 ^ k * a → 3 * 2 ^ k * a ≤ 2 ^ n →
    2 ^ (k + 1) * ((k : ℤ) * a) + 2 ^ n ≤ 2 ^ (k + 1) * prof n a := by
  induction k with
  | zero =>
    intro n a h h'
    have := prof_half (n := n) (a := a) (by simpa using h) (by simpa using h')
    push_cast; linarith
  | succ k ih =>
    intro n a h h'
    rcases n with _ | n
    · exfalso
      have h0 : a ≠ 0 := by rintro rfl; simp at h
      have h1 : 1 ≤ 2 ^ (k + 1) * a := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero h0)
      rw [mul_assoc] at h'; omega
    · have := ih (n := n) (a := a) (by rw [pow_succ, pow_succ] at h; nlinarith)
        (by rw [pow_succ, pow_succ] at h'; nlinarith)
      rw [prof_succ]; push_cast
      rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) n]; linarith

lemma ed_two (m : ℕ) : 2 * (ed m : ℤ) ≤ m * (m - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · rcases n with _ | n
      · simp [ed]
      · have := ih (n + 1) (by omega)
        rw [ed_even]; push_cast at this ⊢; nlinarith
    · rcases n with _ | n
      · simp [ed]
      · have h1 := ih (n + 1) (by omega)
        have h2 := ih (n + 1 + 1) (by omega)
        rw [ed_odd]; push_cast at h1 h2 ⊢; nlinarith

lemma ed_four (m : ℕ) : 4 * ed m ≤ m ^ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · rcases n with _ | _ | n
      · simp [ed]
      · simp [ed]
      · have := ih (n + 2) (by omega)
        rw [ed_even]; nlinarith
    · rcases n with _ | n
      · simp [ed]
      · have h1 := ih (n + 1) (by omega)
        have h2 := ih (n + 1 + 1) (by omega)
        rw [ed_odd]; nlinarith

/-- Growth of the number of internal edges past a power of two. -/
lemma ed_growth (k : ℕ) : ∀ m : ℕ,
    4 * 2 ^ k * (ed m : ℤ) ≤ 2 * k * 2 ^ k * m + 3 * m * (m - 2 ^ k) := by
  induction k with
  | zero =>
    intro m
    have h1 := ed_two m
    have h2 : (0 : ℤ) ≤ m * (m - 1) := by
      rcases m with _ | m
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    simp only [pow_zero, Nat.cast_zero]; nlinarith
  | succ k ih =>
    intro m
    have hk : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · have := ih n
      rw [ed_even, pow_succ]; push_cast; nlinarith
    · have h1 := ih n
      have h2 := ih (n + 1)
      rw [ed_odd, pow_succ]; push_cast at h1 h2 ⊢; nlinarith

/-- `ed` by structural recursion on a bound for the number of binary digits. -/
def edFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n ≤ 1 then 0 else edFuel k (n / 2) + edFuel k ((n + 1) / 2) + n / 2

lemma edFuel_eq (k : ℕ) : ∀ n, n ≤ 2 ^ k → edFuel k n = ed n := by
  induction k with
  | zero => intro n h; have : n = 0 ∨ n = 1 := by simp at h; omega
            rcases this with rfl | rfl <;> simp [edFuel, ed]
  | succ k ih =>
    intro n h
    rw [pow_succ] at h
    rcases n with _ | _ | n
    · simp [edFuel, ed]
    · simp [edFuel, ed]
    · rw [edFuel, ite_eq_right (by omega), ih _ (by omega), ih _ (by omega), ed]

variable {α : Type*} [DecidableEq α]

/-- Edge-isoperimetric inequality for an arbitrary family, given by a Boolean predicate. -/
lemma edge_iso (S : Finset α) (p : Finset α → Bool) :
    (prof #S #{t ∈ S.powerset | p t} : ℝ) ≤
      edge S (fun i t => |(if p (insert i t) then (1 : ℝ) else 0) - if p t then 1 else 0|) := by
  induction S using Finset.induction_on generalizing p with
  | empty => cases h : p ∅ <;> simp [edge, prof, ed, h, filter_singleton]
  | insert a S ha ih =>
    set k0 := #{t ∈ S.powerset | p t} with hk0
    set k1 := #{t ∈ S.powerset | p (insert a t)} with hk1
    have hk : #{t ∈ (insert a S).powerset | p t} = k0 + k1 := by
      rw [hk0, hk1, card_filter, card_filter, card_filter]
      exact sum_powerset_insert ha _
    have h0 := ih p
    have h1 := ih (fun t => p (insert a t))
    have hD : |(k1 : ℝ) - k0| ≤ ∑ t ∈ S.powerset,
        |(if p (insert a t) then (1 : ℝ) else 0) - if p t then 1 else 0| := by
      refine le_trans (le_of_eq ?_) (abs_sum_le_sum_abs _ _)
      rw [sum_sub_distrib, hk0, hk1]; simp
    have hs : |(k1 : ℝ) - k0| + prof #S k0 + prof #S k1 ≥ prof (#S + 1) (k0 + k1) := by
      have h := ed_add k0 k1
      have h' : |(k1 : ℤ) - k0| + prof #S k0 + prof #S k1 ≥ prof (#S + 1) (k0 + k1) := by
        unfold prof; push_cast
        rcases le_total k0 k1 with hle | hle
        · rw [abs_of_nonneg (by omega)]; rw [min_eq_left hle] at h; zify at h; nlinarith
        · rw [abs_of_nonpos (by omega)]; rw [min_eq_right hle] at h; zify at h; nlinarith
      exact_mod_cast h'
    rw [hk, card_insert_of_notMem ha, edge_insert ha, edge_add]
    have e : edge S (fun i t => |(if p (insert i (insert a t)) then (1 : ℝ) else 0)
          - if p (insert a t) then 1 else 0|)
        = edge S (fun i t => |(if p (insert a (insert i t)) then (1 : ℝ) else 0)
          - if p (insert a t) then 1 else 0|) :=
      edge_congr fun i t => by rw [Finset.insert_comm i a t]
    rw [e]
    linarith

end Sixteenth
