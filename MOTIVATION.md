# What can the computer observe?

[Overview](README.md) · [Run the experiments](examples/README.md) · [Eight papers](papers/README.md)

Prepare a qubit in state $|0\rangle$. Apply a Hadamard gate $H$. If we measure in the computational basis now, either answer occurs with probability $1/2$. Insert a phase flip $Z$ and ask the same question. The odds are still even.

Now choose a different ending. Skip the measurement, apply one more $H$ and then read the bit. Without the phase flip we get $0$ every time. With it we get $1$ every time.

**Where did the machine keep the distinction while the detector was insensitive to it?**

## The conjecture

Suppose we build the computer, its clock, its controls and the apparatus that records the answer out of the same underlying classical system. A wire carries a signal that another part of the machine can receive. A memory stores a distinction that some later operation can use. These are properties of interactions at the scale of the machine. Many finer configurations can realize the same signal or record.

Our conjecture is that quantum behavior can arise at this scale because the available interactions leave some physically consequential distinctions unresolved. Averaging over them can give stochastic, history-dependent evolution. When a later interaction can bring those distinctions back into the record, a description that retains their relations can carry phase. We ask when the resulting laws of preparation, transformation and measurement admit a common quantum-state description.

An unread record can also suppress interference. If two alternatives leave the same signal in the rest of the device, their signed contributions can cancel. If they leave distinguishable records there, ignoring the distinction at the display need not restore the cancellation. The physical question is which of these interactions the machine implements.

A simple classical clock illustrates one part of the idea. Let it cycle through four positions $j=0,1,2,3$, displaying $1,0,-1,0$. A zero can precede either sign. The coordinate $i^j$ keeps exactly the distinction the display lost. Each tick multiplies it by $i$, and the display reads its real part. We have a complex phase and memory. We still have to explain why alternatives interfere, why probabilities follow the Born rule and how several systems compose.

To test the conjecture, specify the microscopic dynamics, preparations and allowed couplings first. Compare two preparation histories by giving them **the same future experiment**. If any allowed continuation distinguishes them statistically, a predictive state must retain that difference. Histories that agree for every continuation can share a predictive state. This criterion tells us which distinctions matter. It gives no general reason for the resulting state space to have quantum geometry.

To explain a sequence of measurements, a physical model must also predict how each measurement changes the system. In the quantum instrument formalism a preparation has a density operator $\rho$. Choosing instrument $a$ and observing outcome $b$ gives the unnormalized state $\mathcal I_{b\mid a}(\rho)$. Each map is completely positive, and for a fixed instrument the sum over outcomes preserves trace.

Let $\mathcal I_j=\mathcal I_{b_j\mid a_j}$, where the controller can choose $a_j$ using earlier outcomes. The probability of the complete record is

$$
\Pr(b_1,\ldots,b_k)=\mathrm{tr}\left[(\mathcal I_k\circ\cdots\circ\mathcal I_1)(\rho)\right].
$$

The same states and maps must work across experiments. We can calibrate them on individual operations and test their predictions on new sequences. A classical emulator can take this law as its specification. A physical theory has to derive it from independent assumptions about the finer dynamics.

## Turning the question around

For simulation we know the target quantum experiment. Can we design classical dynamics whose own controller sees exactly that experiment?

### Circuits as words

Luis Fernando Rosario Freytes proposed formulating the simulation problem in the language of gates. Fix a register. Each gate with its wire labels is a symbol, and a circuit is a word in this alphabet, read from left to right. Starting from $|0\rangle$, the words `H` and `H Z` give the same probabilities when we measure in the computational basis. Append the same symbol `H` to both. The word `H H` now gives zero with certainty, and `H Z H` gives one.

Fix an input state and a final observable. Let $F(w)$ be its expectation after executing the word $w$. Two prefixes $p$ and $q$ are equivalent for this task if

$$
F(ps)=F(qs)\quad\text{for every suffix }s.
$$

This is a **right congruence**. If the prefixes are equivalent, appending the same gate $g$ preserves equivalence because $gs$ is itself a suffix. In the [language of weighted automata](https://proceedings.mlr.press/v57/arrivault16.pdf#page=4), the matrix with entries $F(ps)$ is the Hankel matrix. Equivalent prefixes have identical rows. Its rank measures the dimension required by an exact linear representation. Finding and updating those coordinates efficiently is a separate problem.

For a controller that uses feedback, each branch has its own word of instructions. The program specifies which symbol to append after each report. To preserve the whole experiment we compare the probabilities of all complete records under every allowed continuation.

### The controller

The controller issues an instruction, receives any reported outcome and chooses its next instruction. Its program counter, input, clock and transcript are coarse records. Together with the finer device variables and a tape of random bits, they form a single classical state. The controller has no instruction to inspect the finer variables. Even the measurement apparatus has to be built into the dynamics. The builder can inspect the implementation for testing. The simulated controller only receives what its instruments report.

Choose one implementation for a given gate set before choosing the controller. At each step the device can use only its retained state, the current instruction and fresh random bits. It cannot look ahead. For each input and each allowed controller we require the same probability for **every complete transcript** as in the quantum experiment. If the controller can see timing, timing belongs to that transcript too. The examples below expose one logical tick per instruction. They give the same answers even when the next instruction is chosen after the last measurement.

### A machine with four preparations

Use four classical bits arranged in two pairs. Let $q$ and $p$ be the parities of the two pairs. To encode parity $b$, draw a fair mask $m$ and set the pair to $(m,m\oplus b)$. Only an allowed measurement can send a parity to the controller.

| Preparation | $q$ | $p$ |
|---|---|---|
| $\lvert 0\rangle$ or $\lvert 1\rangle$ | $0$ or $1$, respectively | fair |
| $\lvert +\rangle$ or $\lvert -\rangle$ | fair | $0$ or $1$, respectively |

The gate $X$ flips one bit of the first pair. $Z$ flips one bit of the second. $H$ exchanges the pairs. A $Z$ measurement reports $q$ and replaces $p$ with an independent fair bit. An $X$ measurement reports $p$ and refreshes $q$. All updates are deterministic given a supply of fair bits.

Start with $q=a$ and $p=U$ for a fair bit $U$. The control bit $s$ determines whether we apply the phase flip.

$$
(a,U)\xrightarrow{H}(U,a)\xrightarrow{Z^s}(U,a\oplus s)
\xrightarrow{H}(a\oplus s,U).
$$

The masks are redundant. Changing either mask while preserving parity leaves every prediction intact. The parities themselves matter. We can read either one, but the machine has no instruction to read both undisturbed.

The intermediate $Z$ detector would see $U$ for either setting. The last swap makes the answer $a\oplus s$ visible. **Actually measuring in the middle changes the experiment.** The refresh erases the parity needed by the last swap. The final bit is now fair even if the controller ignores the intermediate report.

Set $s=0$ and consider both inputs $a=0,1$. The two distributions for an intermediate $Z$ test are identical. Any fixed stochastic map applied to those distributions must give identical answers. Yet the uninterrupted two-gate experiment returns the input exactly. Its dynamics cannot factor through that one-bit distribution alone. The controller may remember the input, so we hold the continuation fixed for both preparations.

Each gate permutes the four preparations just as its quantum counterpart does, up to global phase. Measuring the fixed parity repeats it with certainty. Measuring the fair one gives either result equally often. In both cases the updated pairs encode the measured eigenstate. Applying this argument conditional on each possible record proves agreement for every finite adaptive program in this fragment.

This is a restricted example of the ideas in [Spekkens’s toy theory](https://doi.org/10.1103/PhysRevA.75.032110). [Catani, Leifer, Schmid and Spekkens](https://doi.org/10.22331/q-2023-09-25-1119) analyze related interference experiments. [Barandes](https://doi.org/10.1016/j.shpsa.2026.102213) studies the relation between quantum dynamics and stochastic processes that need not factor through intermediate configurations. The four preparations give no model of arbitrary rotations or entangled systems.

### When the information survives but the readout fails

Try another classical implementation. Draw a fresh fair bit $y$. Given a current bit $x$ and a sign bit $h$, perform the reversible update $(x,y,h)\mapsto(y,x,h\oplus xy)$. The first position carries the new bit. Store the old one out of reach of the controller. Define the difference of the two sign populations by $d(x)=\Pr(x,h=0)-\Pr(x,h=1)$. Splitting the incoming population equally gives

$$
d'(y)=\frac12\sum_{x=0}^1(-1)^{xy}d(x)=\frac{(Hd)(y)}{\sqrt{2}}.
$$

This is the stochastic Hadamard mechanism studied by [Braun and Müller](https://doi.org/10.1088/1367-2630/ac4b0f). After two such steps from zero the ordinary bit is still fair. The signed difference is $(1/2,0)$. We can recover the quantum answer from the ensemble, yet reading a single ordinary bit gives the wrong law.

More generally, start in a basis state with positive sign and defer measurement to the end. Use $t$ Hadamards, bit flips, controlled bit flips and diagonal $Z$, $CZ$ or $CCZ$ gates. Each diagonal gate toggles the sign when all its specified bits are one. The final address $\pi(u)$ is affine in the $t$ random choices $u$ and the accumulated sign exponent $f(u)$ has degree at most three. The exact amplitude numerator and output probability are

$$
A(x)=\sum_{u:\pi(u)=x}(-1)^{f(u)},\qquad
\Pr_{\mathrm{quantum}}(x)=2^{-t}A(x)^2.
$$

Opposite signs at the same address cancel **before** we square. For instance, put a $CCZ$ between two layers of three Hadamards on $000$. At $000$ seven histories contribute $+1$ and one contributes $-1$. The quantum probability is $36/64$. Counting arrivals alone gives $8/64$.

### Building the detector

We can make a classical address obey the squared law. Represent each address $x$ by $A(x)^2$ equally likely tickets. A run holds one address and its ticket number. For a Hadamard, two partner addresses with signed numerators $a,b$ acquire numerators $a+b,a-b$. Concatenate their ticket ranges, append one fair bit to each ticket number and split the doubled range into two blocks. This works because

$$
(a+b)^2+(a-b)^2=2(a^2+b^2).
$$

The block containing our ticket becomes its new address. A measurement reports the requested address bit and discards incompatible amplitudes. Conditional on that report, the surviving tickets are still uniform. The integers now describe an unnormalized branch. The probability of address $x$ on this branch is $A(x)^2/\sum_y A(y)^2$ over the surviving addresses. The same rule can therefore continue after a measurement. [Bravyi, Gosset and Liu](https://doi.org/10.1103/PhysRevLett.128.220503) give a general gate-by-gate sampling method. Our [worked example](examples/README.md) uses integer counts to show the redistribution explicitly.

Here is the cost. The executable keeps a table of $2^n$ signed integers on $n$ wires and scans it for every gate. Each Hadamard uses one fresh fair bit. After $t$ Hadamards there are at most $2^t$ tickets on any branch, so each numerator and ticket index takes $O(t+1)$ bits. The current ticket alone cannot tell us where to split the next range. The model also allows joint updates across wires. It makes no claim of spatial locality.

### Why the square?

We can derive the weight from the ticket update. Give an address with signed integer count $a$ a weight $w(a)$, with $w(0)=0$ and $w(1)=1$. Use the same rule at every address and every stage. If appending a fair bit doubles the tickets and a Hadamard redistributes them within each pair, we need

$$
w(a+b)+w(a-b)=2w(a)+2w(b).
$$

Test the rule on arbitrary integer inputs. Setting $a=0$ gives evenness. Setting $b=1$ gives a constant second difference of two. Starting at zero and one, induction yields $w(a)=a^2$. This explains the detector weight under the accounting rule. We still assumed signed addition before detection and conservation of the doubled count for every input pair.

### The same parity can leave two different states

Prepare two qubits in $|++\rangle$. Use one of two devices.

- **Measure the parity.** Start an extra qubit at zero and flip it once for each input bit equal to one. Measure the extra qubit.
- **Measure both bits.** Read each input separately and report only their parity.

Both devices give identical parity probabilities for every input. Apply a Hadamard to each original wire and read them. After the first device the two answers always agree. The even branch retained $(|00\rangle+|11\rangle)/\sqrt 2$ and the odd branch retained $(|01\rangle+|10\rangle)/\sqrt 2$. After the second device each branch is a mixture of its two strings. The final bits agree half the time.

The [ticket experiment](examples/README.md) gives total variation distance $1/2$ between the complete records. Even knowing the probability of each parity on every input leaves the next observation undetermined. The simulator must specify how the measurement changes the state.

### How long does a private copy last?

A detector can add a bit into a register, then add a second bit into that same register. Two histories with identical final parity can interfere again if nothing else retained the first value. Copy the first value out to a second device, even one that nobody reads, and the two histories can now have orthogonal labels. A model of the next experiment has to specify this difference.

The [worked example and code](research/hidden_records/README.md) test that choice on a circuit. The [supplement](research/hidden_records/records.pdf) starts with finite detector resolution, then assumes the usual quantum update rule. Its final calculation bounds how a relative error in a two-port intensity test accumulates on circuit amplitudes. It assumes access to the calibrated inputs, including ones with very small intensity. Deriving that access and the update rule from more microscopic dynamics remains open.

## What can we afford to forget?

Fix the permitted future experiments. Identify two preparations if every such continuation gives the same distribution of records. This is the coarsest exact predictive description for that interface. Any sufficient description must distinguish different classes. After any observed event of positive probability, equality of joint laws implies equality of the conditional laws of the remaining records. This lets us update a class when the allowed experiments include those continuations. Neither finding the class nor updating it is automatically cheap.

For linear predictions there is a useful equivalent test. Arrange the probabilities in a matrix with one row per preparation and one column per future experiment and record. A representation using $d$ real coordinates and linear readouts factors this matrix through dimension $d$, so its rank is at most $d$. A row basis attains the rank for those predictions. This does not supply efficient updates, finite precision or a positive stochastic realization.

The [feedback experiment](benchmarks/continuations/README.md) makes the choice of columns concrete. A final phase flip leaves every terminal probability unchanged. After measuring a tail bit, the controller can sometimes bring the two control amplitudes together. The resulting joint laws differ by $2^{-m}$ in total variation. A description sufficient for all terminal queries fails on this single continuation. Yet with the width and two preparations fixed, one retained bit specifying the phase suffices. The direct sampler in the example separates that memory cost from the fresh random bits used to produce each record.

[M6, Section 8](papers/mixed_representation/local_measurements.tex) gives another example. A classical sampler can answer any one of a family of local measurement requests exactly. A single replacement state built from a stabilizer sum and one matrix product state or binary tree tensor network needs an exponential budget to match them all to sufficiently small constant error. Even the exact local answers omit a shift that a different experiment can read in full.

If we need a whole output record, [M1 and M4](papers/README.md) ask when we can cancel histories early or reuse work across probability queries. For one expectation, M2A, M2B and M3 track which terms and how much precision we actually need. M5 and M6 ask how far a compact state description takes us. M7 asks what it costs to find useful coordinates.

The distinction matters even for a single decision. With a promise $|E|\ge 1/3$, a deterministic estimate of $E$ within $1/6$ settles its sign. Independent samples taking values $-1$ and $1$ with mean $E$ give a randomized decision by averaging. To obtain a general deterministic polynomial-time result we would have to pay for finding the representation, updating it, controlling precision and reading the answer on every promised input. For emulation we must also count random bits, storage, communication and the cost of each intervention.

The physical conjecture motivates the choice of questions. The [eight papers](papers/README.md) stand on their stated mathematical assumptions. They establish results for specific inputs and tasks. The origin of the quantum laws and the general complexity question remain open.
