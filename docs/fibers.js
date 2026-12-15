// Exactly the six permutations of the multiset {1,1,2,2}.
const inputs = ['1122', '1212', '1221', '2112', '2121', '2211'];
function pass(word, mode) {
  const stack = [];
  let out = '';
  for (const x of word) {
    while (stack.length && (stack.at(-1) < x || (mode === 'tortoise' && stack.at(-1) === x))) {
      out += stack.pop();
    }
    stack.push(x);
  }
  return out + stack.reverse().join('');
}
const plot = document.querySelector('#plot');
const buttons = document.querySelectorAll('button[data-mode]');
function draw(mode) {
  for (const button of buttons) button.setAttribute('aria-pressed', String(button.dataset.mode === mode));
  const words = inputs.map(w => pass(w, mode));
  const outputs = [...new Set(words)];
  const colors = ['#126553', '#bd4925', '#5857a2'];
  const y = i => 42 + i * 33;
  const center = i => outputs.length === 1 ? 124.5 : 59 + 66*i;
  let svg = '<g class="axis"><text x="4" y="13">INPUT</text><text x="289" y="13">OUTPUT</text><text x="432" y="13" text-anchor="end">COUNT</text></g>';
  function digits(w,x,row) {
    return [...w].map((v,i) => '<text class="digit" x="'+(x+i*20)+'" y="'+(row+5)+'">'+v+'</text>').join('');
  }
  inputs.forEach((w,i) => {
    const j = outputs.indexOf(words[i]);
    svg += digits(w,8,y(i)) + '<g stroke="'+colors[j]+'" fill="'+colors[j]+'"><circle cx="94" cy="'+y(i)+'" r="3"/><path d="M94 '+y(i)+' C174 '+y(i)+' 188 '+center(j)+' 266 '+center(j)+'" fill="none" stroke-width="2" opacity=".85"/></g>';
  });
  outputs.forEach((w,j) => {
    const n = words.filter(o => o===w).length;
    svg += '<circle cx="266" cy="'+center(j)+'" r="4.2" fill="'+colors[j]+'"/>'+digits(w,293,center(j))+'<text x="430" y="'+(center(j)+7)+'" fill="'+colors[j]+'" class="total" text-anchor="end">'+n+'</text>';
  });
  plot.innerHTML = svg;
  plot.setAttribute('aria-label', inputs.map((w,i) => w+' becomes '+words[i]).join('. '));
  document.querySelector('#caption').textContent = mode==='tortoise'
    ? 'Tortoise pops equal letters. Three inputs give 1122, two give 1212 and one gives 2112.'
    : 'Hare keeps equal letters together on the stack. All six inputs give 1122.';
}
buttons.forEach(button => button.addEventListener('click', () => draw(button.dataset.mode)));
draw('tortoise');
